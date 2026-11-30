-- Prove2me | Theorems.hex_ca.hex_5c.Thm_PI_IwaMeasEx_LP_mem_uniA_iff
-- name    : PI.IwaMeasEx.LP.mem_uniA_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:03:14.463308+00:00
-- url     : https://prove2.me/theorems/ca5c1fc5-0faf-542a-aa5c-d62c3038a649
-- title:
--   LP: mem uni A iff
-- statement:
--   The LP construction uses the mem uni A iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqSmulOfSub.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/EqSmulOfSub.lean#L70-L75

import Definitions.hex_a9.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_TBlkEqTFMulProdTV
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.LP
open MeasureTheory MeasureTheory.Measure Topology Set NumberField
open scoped ENNReal NNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.L2.S.S7.WittLeviSubgroups PI.IwaMeasEx.AfT
variable {I : AutInst} {J : ℕ} (Fr : WittFrame I J) (c : Composition J)

theorem PI.IwaMeasEx.LP.mem_uniA_iff (x : I.GA) : x ∈ Fr.uniA c ↔ (∀ v, x.1 v ∈ uniV Fr c v) ∧ x.2 ∈ uniF Fr c := by sorry
