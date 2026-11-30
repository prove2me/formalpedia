-- Prove2me | Theorems.hex_bf.hex_22.Thm_P2M_MassDataIdxSteps_psiV_hA__d3ebf7ac3cb0
-- name    : P2M_MassDataIdxSteps_psiV_hA__d3ebf7ac3cb0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:34:22.992675+00:00
-- url     : https://prove2.me/theorems/bf227421-f57f-596b-bbb7-7ee3263d1fb1
-- title:
--   P2 M Mass Data Idx Steps psi V h A  d3ebf7ac3cb0: P2 M Mass Data Idx Steps psi V h A  d3ebf7ac3cb0
-- statement:
--   The P2 M Mass Data Idx Steps psi V h A  d3ebf7ac3cb0 construction uses the P2 M Mass Data Idx Steps psi V h A  d3ebf7ac3cb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/PsiVHA.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/PsiVHA.lean#L54-L68

import Definitions.hex_eb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulGL
import Definitions.hex_3b.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReductionImageOfAdaptedMod
import Definitions.hex_a0.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondEmbeddingEqStar
import Definitions.hex_8d.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_ThetaEpsCases
import Definitions.hex_be.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PsiVHA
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
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))

theorem P2M_MassDataIdxSteps_psiV_hA__d3ebf7ac3cb0 (x y : Formalism.L2.SG.HidaSetting.VA X.B.I) :
    PI.FinKW.psiV X.B.I p.1 (hA X.B.I x y) =
      hR (FpX X p) X.B.I.cm.sig X.B.I.J (PI.FinKW.vecV X.B.I p.1 x) (PI.FinKW.vecV X.B.I p.1 y) := by sorry

alias «MassDataIdxSteps».«psiV_hA'» := P2M_MassDataIdxSteps_psiV_hA__d3ebf7ac3cb0
