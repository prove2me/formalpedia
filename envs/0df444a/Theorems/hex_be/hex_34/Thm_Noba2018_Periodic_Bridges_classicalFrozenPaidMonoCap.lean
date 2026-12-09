-- Prove2me | Theorems.hex_be.hex_34.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCap
-- name    : Noba2018.Periodic.Bridges.classicalFrozenPaidMonoCap
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:01:10.876348+00:00
-- url     : https://prove2.me/theorems/be346756-787c-50e0-a053-96969f16514e
-- title:
--   ClassicalFrozenPaidMonoCap
-- statement:
--   Localize the actual classical dividend measure at a cofinal source cutoff and preserve the original payment convention at ruin.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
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

private theorem rightLimit_le_later
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) {s t : ℝ≥0} (hst : s < t) :
    rightLimit D s ω ≤ D t ω := by
  unfold rightLimit
  exact ciInf_le ⟨D s ω, by
    rintro _ ⟨u, rfl⟩
    exact hD.2.1 ω u.property.le⟩ (⟨t, hst⟩ : Ioi s)

/-- The actual accumulated payable mass, frozen at a finite closed stopped
horizon. At positive ruin this excludes the payment right atom. At zero it
includes the admissible initial atom, even if ruin is immediate. -/
noncomputable def classicalFrozenPaid (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) (θ t : ℝ≥0) : ℝ :=
  if t < θ then rightLimit D t ω
  else if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω then rightLimit D θ ω
  else D θ ω

/-- Actual frozen payouts are monotone and are bounded by the chosen
uncontrolled band, even when the last reserve has a large negative jump. -/

theorem Noba2018.Periodic.Bridges.classicalFrozenPaidMonoCap (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ) (x B : ℝ)
    (hD : IsAdmissible X x D) (ω : Ω) (θ : ℝ≥0)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hB : ∀ t ≤ θ, x + X.X t ω ≤ B) :
    Monotone (classicalFrozenPaid X D x ω θ) ∧
      ∀ t, 0 ≤ classicalFrozenPaid X D x ω θ t ∧
        classicalFrozenPaid X D x ω θ t ≤ B := by sorry
