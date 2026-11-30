-- Prove2me | Theorems.hex_91.hex_aa.Thm_P2M_MassDataIdxSteps_imA_bw_eps__3ee18982dc7c
-- name    : P2M_MassDataIdxSteps_imA_bw_eps__3ee18982dc7c
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:54:16.416541+00:00
-- url     : https://prove2.me/theorems/91aabdb3-bd96-55f8-9d8e-2d2b75c59302
-- title:
--   P2 M Mass Data Idx Steps im A bw eps  3ee18982dc7c: P2 M Mass Data Idx Steps im A bw eps  3ee18982dc7c
-- statement:
--   The P2 M Mass Data Idx Steps im A bw eps  3ee18982dc7c construction uses the P2 M Mass Data Idx Steps im A bw eps  3ee18982dc7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImABwdEps.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImABwdEps.lean#L24-L26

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

theorem P2M_MassDataIdxSteps_imA_bw_eps__3ee18982dc7c (p : TypX X) (i : Fin D.R.k) :
    (1 - epsP X p) • PI.FinKW.vecV X.B.I p.1 (X.bw i) = 0 := by sorry

alias «MassDataIdxSteps».«imA_bw_eps'» := P2M_MassDataIdxSteps_imA_bw_eps__3ee18982dc7c
