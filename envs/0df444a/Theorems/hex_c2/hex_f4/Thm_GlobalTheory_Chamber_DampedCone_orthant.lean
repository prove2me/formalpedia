-- Prove2me | Theorems.hex_c2.hex_f4.Thm_GlobalTheory_Chamber_DampedCone_orthant
-- name    : GlobalTheory.Chamber.DampedCone.orthant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:43.341797+00:00
-- url     : https://prove2.me/theorems/c2f4bc9a-0ea8-4a0a-9545-c99bad193bdc
-- title:
--   Damped Cone: orthant
-- statement:
--   The Damped Cone construction uses the orthant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L12-L21

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone

theorem GlobalTheory.Chamber.DampedCone.orthant {ι : Type} [Fintype ι] (c : ι → ℂ) (hc : ∀ i, (c i).re < 0) :
    Integrable (fun t : ι → ℝ => ∏ i, (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => Complex.exp (c i * s)) (t i)) ∧
    ∫ t : ι → ℝ, ∏ i, (Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => Complex.exp (c i * s)) (t i) = ∏ i, -(c i)⁻¹ := by sorry
