-- Prove2me | Theorems.hex_d2.hex_38.Thm_GlobalTheory_Chamber_DampedCone_apex_mem
-- name    : GlobalTheory.Chamber.DampedCone.apex_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:02:11.988803+00:00
-- url     : https://prove2.me/theorems/d238bb62-9dfe-4368-a268-454488ee3406
-- title:
--   Damped Cone: apex mem
-- statement:
--   The Damped Cone construction uses the apex mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L241-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L241-L241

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

theorem GlobalTheory.Chamber.DampedCone.apex_mem (hRS : R ⊆ S) (Y : A0 k) : pr S Y - pr R Y ∈ aP S := by sorry
