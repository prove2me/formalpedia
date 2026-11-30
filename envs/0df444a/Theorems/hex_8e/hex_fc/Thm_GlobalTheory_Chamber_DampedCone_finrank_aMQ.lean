-- Prove2me | Theorems.hex_8e.hex_fc.Thm_GlobalTheory_Chamber_DampedCone_finrank_aMQ
-- name    : GlobalTheory.Chamber.DampedCone.finrank_aMQ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:02:07.883732+00:00
-- url     : https://prove2.me/theorems/8efc70a2-a21c-46f7-981e-bace73b614d8
-- title:
--   Damped Cone: finrank a MQ
-- statement:
--   The Damped Cone construction uses the finrank a MQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L227-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L227-L231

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

theorem GlobalTheory.Chamber.DampedCone.finrank_aMQ {P R : Finset (SV k)} (h : IsPar P) (e : R ⊆ P) :
    Module.finrank ℝ (aMQ (aP P) R) + R.card = P.card := by sorry
