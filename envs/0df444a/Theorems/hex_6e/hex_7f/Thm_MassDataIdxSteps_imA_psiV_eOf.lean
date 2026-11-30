-- Prove2me | Theorems.hex_6e.hex_7f.Thm_MassDataIdxSteps_imA_psiV_eOf
-- name    : MassDataIdxSteps.imA_psiV_eOf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:53:59.251036+00:00
-- url     : https://prove2.me/theorems/6e7f74ee-226e-5b6e-9020-0941ab463a66
-- title:
--   Mass Data Idx Steps: im A psi V e Of
-- statement:
--   The Mass Data Idx Steps construction uses the im A psi V e Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAPsiVScPSame.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAPsiVScPSame.lean#L16-L19

import Definitions.hex_fe.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAVecVMulVec
import Definitions.hex_3e.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAPsiVScPSame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem MassDataIdxSteps.imA_psiV_eOf (v : HeightOneSpectrum (𝓞 X.B.I.F)) (a : Formalism.MainNotions.S.Af X.B.I.F) :
    PI.FinKW.psiV X.B.I v (eOf X.B.I a) = algebraMap (Fv X.B.I.F v) (Fv X.B.I.F v ⊗[X.B.I.F] X.B.I.E) (a v) := by sorry
