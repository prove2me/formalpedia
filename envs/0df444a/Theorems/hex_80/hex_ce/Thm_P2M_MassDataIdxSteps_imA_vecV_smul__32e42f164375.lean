-- Prove2me | Theorems.hex_80.hex_ce.Thm_P2M_MassDataIdxSteps_imA_vecV_smul__32e42f164375
-- name    : P2M_MassDataIdxSteps_imA_vecV_smul__32e42f164375
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:54:06.298803+00:00
-- url     : https://prove2.me/theorems/80cef874-4000-5e61-b11f-9fac05ace8bd
-- title:
--   P2 M Mass Data Idx Steps im A vec V smul  32e42f164375: P2 M Mass Data Idx Steps im A vec V smul  32e42f164375
-- statement:
--   The P2 M Mass Data Idx Steps im A vec V smul  32e42f164375 construction uses the P2 M Mass Data Idx Steps im A vec V smul  32e42f164375 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAPsiVScPSame.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAPsiVScPSame.lean#L49-L52

import Definitions.hex_fe.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAVecVMulVec
import Definitions.hex_3e.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAPsiVScPSame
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
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)

theorem P2M_MassDataIdxSteps_imA_vecV_smul__32e42f164375 (v : HeightOneSpectrum (𝓞 X.B.I.F)) (t : X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F)
    (w : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F) :
    PI.FinKW.vecV X.B.I v (t • w) = PI.FinKW.psiV X.B.I v t • PI.FinKW.vecV X.B.I v w := by sorry

alias «MassDataIdxSteps».«imA_vecV_smul'» := P2M_MassDataIdxSteps_imA_vecV_smul__32e42f164375
