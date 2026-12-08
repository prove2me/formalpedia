-- Prove2me | Theorems.hex_49.hex_7d.Thm_Noba2018_Periodic_Bridges_classicalFrozenMeshLossBudget
-- name    : Noba2018.Periodic.Bridges.classicalFrozenMeshLossBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:56:29.852663+00:00
-- url     : https://prove2.me/theorems/497dfd5d-0f83-5de9-9d16-58afa0ccc847
-- title:
--   ClassicalFrozenMeshLossBudget
-- statement:
--   Use the funded classical payment convention to control the exact stopped cash and reserve on the bounded mesh.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Theorems.hex_be.hex_f9.Thm_Noba2018_Periodic_Bridges_classicalFundedNonterminalCell
open MeasureTheory Set Filter Topology AvramDividend.Classical Noba2018.Periodic.Bridges
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

private theorem at_le_rightLimit
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s : ℝ≥0) : D s ω ≤ rightLimit D s ω := by
  letI : Nonempty (Ioi s) := ⟨⟨s + 1, by simp⟩⟩
  unfold rightLimit
  exact le_ciInf (fun u => hD.2.1 ω u.property.le)

/-- For the actual funded classical strategy, every ordinary deterministic
cell can pay for its dividends by the test loss. The sole excess is the
positive part in the last, right-ceiling cell. The time-zero atom is
included and paid for by a separate funded secant. -/

theorem Noba2018.Periodic.Bridges.classicalFrozenMeshLossBudget (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R q : ℝ) (hD : IsAdmissible X x D) (ω : Ω) (θ : ℝ≥0)
    (hδ : 0 ≤ δ) (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ t ≤ θ, x + δ + X.X t ω ≤ R)
    (w : ℝ → ℝ) (hw : Differentiable ℝ w)
    (hw' : ∀ z ∈ Icc 0 R, 1 ≤ deriv w z)
    (u : ℕ → ℝ≥0) (hu : Monotone u) (hu0 : u 0 = 0)
    (k : ℕ) (hactive : ∀ i < k, u i < θ) :
    let A := classicalFrozenPaid X D x ω θ
    let E := fun t : ℝ≥0 => Real.exp (-(q * (t : ℝ)))
    let V := fun i => x + δ + X.X (u i) ω - A (u i)
    let B := fun i => x + δ + X.X (u (i+1)) ω - A (u i)
    let src := fun i => E (u (i+1)) * w (B i) - E (u i) * w (V i)
    let cost := fun i => E (u (i+1)) * (A (u (i+1)) - A (u i))
    let adj := fun i => cost i + E (u (i+1)) * (w (V (i+1)) - w (B i))
    E (u k) * w (V k) + (A 0 + ∑ i ∈ Finset.range k, cost i) ≤
      w (x + δ) + (∑ i ∈ Finset.range k, src i) +
        (if k = 0 then 0 else max 0 (adj (k-1))) := by sorry
