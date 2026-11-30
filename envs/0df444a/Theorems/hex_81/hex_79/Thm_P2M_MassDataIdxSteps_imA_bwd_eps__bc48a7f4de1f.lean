-- Prove2me | Theorems.hex_81.hex_79.Thm_P2M_MassDataIdxSteps_imA_bwd_eps__bc48a7f4de1f
-- name    : P2M_MassDataIdxSteps_imA_bwd_eps__bc48a7f4de1f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:54:16.680949+00:00
-- url     : https://prove2.me/theorems/8179a520-c22d-5143-b80d-fb2623e1b9ed
-- title:
--   P2 M Mass Data Idx Steps im A bwd eps  bc48a7f4de1f: P2 M Mass Data Idx Steps im A bwd eps  bc48a7f4de1f
-- statement:
--   The P2 M Mass Data Idx Steps im A bwd eps  bc48a7f4de1f construction uses the P2 M Mass Data Idx Steps im A bwd eps  bc48a7f4de1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImABwdEps.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImABwdEps.lean#L28-L31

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

theorem P2M_MassDataIdxSteps_imA_bwd_eps__bc48a7f4de1f (p : TypX X) (i : Fin D.R.k) :
    (1 - epsP X p) • PI.FinKW.vecV X.B.I p.1 (X.bwd i) = PI.FinKW.vecV X.B.I p.1 (X.bwd i) := by sorry

alias «MassDataIdxSteps».«imA_bwd_eps'» := P2M_MassDataIdxSteps_imA_bwd_eps__bc48a7f4de1f
