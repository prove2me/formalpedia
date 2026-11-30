-- Prove2me | Theorems.hex_57.hex_ae.Thm_GlobalTheory_Chamber_DampedCone_apex_mem_aMQ
-- name    : GlobalTheory.Chamber.DampedCone.apex_mem_aMQ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:35.40126+00:00
-- url     : https://prove2.me/theorems/57aee9f9-88ca-4b7a-ac28-36c6e3a1b495
-- title:
--   Damped Cone: apex mem a MQ
-- statement:
--   The Damped Cone construction uses the apex mem a MQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L243-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L243-L247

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

theorem GlobalTheory.Chamber.DampedCone.apex_mem_aMQ (hSP : S ⊆ P) (hRS : R ⊆ S) (Y : A0 k) : pr S Y - pr R Y ∈ aMQ (aP P) R := by sorry
