-- Prove2me | Theorems.hex_8a.hex_1e.Thm_GlobalTheory_Chamber_DampedCone_pr_mem
-- name    : GlobalTheory.Chamber.DampedCone.pr_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:01:32.09407+00:00
-- url     : https://prove2.me/theorems/8a1e600d-8cd9-5941-a9bf-7b2656df914a
-- title:
--   Damped Cone: pr mem
-- statement:
--   The Damped Cone construction uses the pr mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L110-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExponentialGammaIntegralFormula.lean#L110-L110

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

theorem GlobalTheory.Chamber.DampedCone.pr_mem (P : Finset (SV k)) (x : A0 k) : pr P x ∈ aP P := by sorry
