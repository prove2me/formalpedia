-- Prove2me | Theorems.hex_c2.hex_ca.Thm_P2M_MassDataIdxSteps_imA_vecV_zero__0e02ea31c712
-- name    : P2M_MassDataIdxSteps_imA_vecV_zero__0e02ea31c712
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:01:51.218137+00:00
-- url     : https://prove2.me/theorems/c2ca3d49-6c53-5de1-8f6d-3f29ee75ef8c
-- title:
--   P2 M Mass Data Idx Steps im A vec V zero  0e02ea31c712: P2 M Mass Data Idx Steps im A vec V zero  0e02ea31c712
-- statement:
--   The P2 M Mass Data Idx Steps im A vec V zero  0e02ea31c712 construction uses the P2 M Mass Data Idx Steps im A vec V zero  0e02ea31c712 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAScPOneInt.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAScPOneInt.lean#L18-L20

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

theorem P2M_MassDataIdxSteps_imA_vecV_zero__0e02ea31c712 (v : HeightOneSpectrum (𝓞 X.B.I.F)) :
    PI.FinKW.vecV X.B.I v (0 : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F) = 0 := by sorry

alias «MassDataIdxSteps».«imA_vecV_zero'» := P2M_MassDataIdxSteps_imA_vecV_zero__0e02ea31c712
