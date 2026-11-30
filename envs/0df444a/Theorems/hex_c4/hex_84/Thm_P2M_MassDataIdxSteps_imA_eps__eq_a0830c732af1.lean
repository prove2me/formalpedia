-- Prove2me | Theorems.hex_c4.hex_84.Thm_P2M_MassDataIdxSteps_imA_eps__eq_a0830c732af1
-- name    : P2M_MassDataIdxSteps_imA_eps__eq_a0830c732af1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:54:13.682104+00:00
-- url     : https://prove2.me/theorems/c48473ad-9ea9-514a-b8ad-6c5cbec79246
-- title:
--   P2 M Mass Data Idx Steps im A eps  eq a0830c732af1: P2 M Mass Data Idx Steps im A eps  eq a0830c732af1
-- statement:
--   The P2 M Mass Data Idx Steps im A eps  eq a0830c732af1 construction uses the P2 M Mass Data Idx Steps im A eps  eq a0830c732af1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImABwdEps.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImABwdEps.lean#L13-L17

import Definitions.hex_f0.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAInModPSplit
import Definitions.hex_b4.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImABwdEps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D)

theorem P2M_MassDataIdxSteps_imA_eps__eq_a0830c732af1 (p : TypX X) :
    1 - epsP X p = PI.FinKW.psiV X.B.I p.1 (sigA X.B.I X.ew) := by sorry

alias «MassDataIdxSteps».«imA_eps'_eq» := P2M_MassDataIdxSteps_imA_eps__eq_a0830c732af1
