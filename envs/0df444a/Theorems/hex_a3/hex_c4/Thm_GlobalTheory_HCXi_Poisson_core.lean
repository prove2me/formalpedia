-- Prove2me | Theorems.hex_a3.hex_c4.Thm_GlobalTheory_HCXi_Poisson_core
-- name    : GlobalTheory.HCXi.Poisson.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:04:00.310449+00:00
-- url     : https://prove2.me/theorems/a3c4493e-08ee-5ee1-85ea-c1561c651e5e
-- title:
--   Poisson: core
-- statement:
--   The Poisson construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/KsetTransitiveOfGram.lean#L141-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/KsetTransitiveOfGram.lean#L141-L210

import Mathlib
import Definitions.hex_16.hex_77.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsKMeas
import Definitions.hex_07.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasure
import Definitions.hex_1e.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsConeMeasurePosRank
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MaximalCompactSubgroupProperties
import Definitions.hex_9a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryOfGramEq
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_KsetTransitiveOfGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 GlobalTheory.HCXi
open scoped ENNReal ComplexOrder
open GlobalTheory GlobalTheory.HCXi GlobalTheory.HCXi.Poisson

theorem GlobalTheory.HCXi.Poisson.core (k r : ℕ) (μK : Measure (Mt k r)) (x : Fin (2 * r + k + 1) → ℂ) (hK : IsKMeas k r μK)
    (hx0 : herm (Hpk k r) x x = 0) (hx1 : sqLen x = 1) (g : Mat k r) (hg : g ∈ GV k r)
    (m : Measure (Fin (2 * r + k + 1) → ℂ)) [SFinite m] (d : ℝ)
    (hae : ∀ᵐ v ∂m, v ≠ 0 ∧ herm (Hpk k r) v v = 0)
    (hhom : ∀ s : ℝ, 0 < s → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ v, f (s * sqLen v) ∂m) = ENNReal.ofReal (s ^ d) * ∫⁻ v, f (sqLen v) ∂m)
    (h0 : (∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen v)) ∂m) ≠ 0)
    (htop : (∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen v)) ∂m) ≠ ∞)
    (hinv : ∀ g ∈ GV k r, (∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen (g *ᵥ v))) ∂m) =
      ∫⁻ v, ENNReal.ofReal (Real.exp (-sqLen v)) ∂m) :
    (∫⁻ κ : Mt k r, ENNReal.ofReal (sqLen ((g * Matrix.of κ) *ᵥ x) ^ d) ∂μK) = 1 := by sorry
