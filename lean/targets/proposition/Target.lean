import Mathlib

def silvaLocalHinge (b x : ℝ) : ℝ := max (x - b) 0

noncomputable def silvaHingeTrapezoidError (b u δ : ℝ) : ℝ :=
  (silvaLocalHinge b (u-δ) + silvaLocalHinge b (u+δ)) / 2 -
    (∫ x in (u-δ)..(u+δ), silvaLocalHinge b x) / (2*δ)

def wishpool_target_prop : Prop :=
  ∀ b u δ : ℝ, 0 < δ →
    |silvaHingeTrapezoidError b u δ| ≤ 2*δ ∧
    (δ < |u-b| → silvaHingeTrapezoidError b u δ = 0)
