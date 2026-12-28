import Target

theorem wishpool_solution : wishpool_target_prop := by
  intro b u δ hd
  have cont : Continuous (silvaLocalHinge b) := by
    unfold silvaLocalHinge
    fun_prop
  have zero (x y : ℝ) (h : x ≤ y) (e : y ≤ b) :
      (∫ t in x..y, silvaLocalHinge b t) = 0 := by
    have eq : Set.EqOn (silvaLocalHinge b) (fun _ => (0 : ℝ)) (Set.uIcc x y) := by
      intro t ht
      rw [Set.uIcc_of_le h] at ht
      exact max_eq_right (sub_nonpos.mpr (ht.2.trans e))
    rw [intervalIntegral.integral_congr eq]
    simp
  have line (x y : ℝ) (h : x ≤ y) (e : b ≤ x) :
      (∫ t in x..y, silvaLocalHinge b t) = (y^2-x^2)/2 - (y-x)*b := by
    have eq : Set.EqOn (silvaLocalHinge b) (fun t => t-b) (Set.uIcc x y) := by
      intro t ht
      rw [Set.uIcc_of_le h] at ht
      exact max_eq_left (sub_nonneg.mpr (e.trans ht.1))
    rw [intervalIntegral.integral_congr eq,intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ => b)
      (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_id,intervalIntegral.integral_const,smul_eq_mul]
  have ord : u-δ ≤ u+δ := by linarith
  by_cases h : u+δ ≤ b
  · have a : silvaHingeTrapezoidError b u δ = 0 := by
      rw [silvaHingeTrapezoidError,zero _ _ ord h]
      simp [silvaLocalHinge,max_eq_right (sub_nonpos.mpr h),
        max_eq_right (sub_nonpos.mpr (ord.trans h))]
    simp [a,hd.le]
  by_cases e : b ≤ u-δ
  · have a : silvaHingeTrapezoidError b u δ = 0 := by
      rw [silvaHingeTrapezoidError,line _ _ ord e,silvaLocalHinge,silvaLocalHinge,
        max_eq_left (sub_nonneg.mpr e),max_eq_left (sub_nonneg.mpr (e.trans ord))]
      field_simp
      ring
    simp [a,hd.le]
  have l : u-δ ≤ b := by linarith
  have r : b ≤ u+δ := by linarith
  have a : silvaHingeTrapezoidError b u δ = (δ^2-(u-b)^2)/(4*δ) := by
    rw [silvaHingeTrapezoidError,← intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable (u-δ) b) (cont.intervalIntegrable b (u+δ)),
      zero _ _ l le_rfl,line _ _ r le_rfl,silvaLocalHinge,silvaLocalHinge,
      max_eq_right (sub_nonpos.mpr l),max_eq_left (sub_nonneg.mpr r)]
    field_simp
    ring
  have v : |u-b| ≤ δ := abs_le.mpr ⟨by linarith,by linarith⟩
  have z : (u-b)^2 ≤ δ^2 := by nlinarith [sq_abs (u-b),abs_nonneg (u-b)]
  refine ⟨?_,fun t => (not_lt_of_ge v t).elim⟩
  rw [a,abs_of_nonneg (div_nonneg (sub_nonneg.mpr z) (by positivity)),
    div_le_iff₀ (by positivity : 0 < 4*δ)]
  nlinarith [sq_nonneg (u-b)]
