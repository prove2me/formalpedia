-- Prove2me | Theorems.hex_cc.hex_1c.Thm_P2M_MassDataIdxSteps_imA_vecV_add__7ec6b575e4bd
-- name    : P2M_MassDataIdxSteps_imA_vecV_add__7ec6b575e4bd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:07:37.278058+00:00
-- url     : https://prove2.me/theorems/cc1c6e68-784b-5dbf-875a-4df11843f86d
-- title:
--   P2 M Mass Data Idx Steps im A vec V add  7ec6b575e4bd: P2 M Mass Data Idx Steps im A vec V add  7ec6b575e4bd
-- statement:
--   The P2 M Mass Data Idx Steps im A vec V add  7ec6b575e4bd construction uses the P2 M Mass Data Idx Steps im A vec V add  7ec6b575e4bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAScPOneInt.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAScPOneInt.lean#L13-L16

import Definitions.hex_3e.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAPsiVScPSame
import Definitions.hex_32.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAScPOneInt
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D)

theorem P2M_MassDataIdxSteps_imA_vecV_add__7ec6b575e4bd (v : HeightOneSpectrum (𝓞 X.B.I.F))
    (a b : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F) :
    PI.FinKW.vecV X.B.I v (a + b) = PI.FinKW.vecV X.B.I v a + PI.FinKW.vecV X.B.I v b := by sorry

alias «MassDataIdxSteps».«imA_vecV_add'» := P2M_MassDataIdxSteps_imA_vecV_add__7ec6b575e4bd
