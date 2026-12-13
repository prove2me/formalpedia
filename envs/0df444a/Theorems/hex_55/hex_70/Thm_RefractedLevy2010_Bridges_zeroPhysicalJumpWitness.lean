-- Prove2me | Theorems.hex_55.hex_70.Thm_RefractedLevy2010_Bridges_zeroPhysicalJumpWitness
-- name    : RefractedLevy2010.Bridges.zeroPhysicalJumpWitness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:52:35.52649+00:00
-- url     : https://prove2.me/theorems/5570ee82-296f-58dc-b13d-d1813ca52849
-- title:
--   Zero expected physical jump reward rules out a positive witness jump
-- statement:
--   The intrinsic physical jump measure counts each jump time. A single positive reward would force the nonnegative integral to be positive.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.zeroPhysicalJumpWitness {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (H : Ω → (ℝ≥0 × ℝ) → ℝ≥0∞) (hH : Measurable (Function.uncurry H))
    (hΔ : ∀ ω, Measurable (fun t : ℝ≥0 => X.X t ω-Function.leftLim (fun s => X.X s ω) t))
    (h0 : (∫⁻ ω, ∫⁻ p, H ω p ∂((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧
          X.X t ω-Function.leftLim (fun s => X.X s ω) t ≠ 0}).map
        (fun t : ℝ≥0 => (t,X.X t ω-Function.leftLim (fun s => X.X s ω) t))) ∂P) = 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
      X.X t ω-Function.leftLim (fun s => X.X s ω) t ≠ 0 →
      H ω (t,X.X t ω-Function.leftLim (fun s => X.X s ω) t) = 0  := by sorry
