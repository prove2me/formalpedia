-- Prove2me | Theorems.hex_60.hex_ca.Thm_GlobalTheory_Chamber_DampedCone_det_gram_gen
-- name    : GlobalTheory.Chamber.DampedCone.det_gram_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:08.689963+00:00
-- url     : https://prove2.me/theorems/60cad628-9537-4369-969a-19a63f6422ec
-- title:
--   Damped Cone: det gram gen
-- statement:
--   The Damped Cone construction uses the det gram gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L300-L309
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L300-L309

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
variable {k : ℕ}
variable {P S R : Finset (SV k)}

theorem GlobalTheory.Chamber.DampedCone.det_gram_gen : (Matrix.gram ℝ (gen P S R)).det =
    (Matrix.gram ℝ fun u : ↥(P \ S) => wt S u).det * (Matrix.gram ℝ fun u : ↥(S \ R) => rt S u).det := by sorry
