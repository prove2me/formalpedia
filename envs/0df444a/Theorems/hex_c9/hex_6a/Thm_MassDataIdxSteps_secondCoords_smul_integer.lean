-- Prove2me | Theorems.hex_c9.hex_6a.Thm_MassDataIdxSteps_secondCoords_smul_integer
-- name    : MassDataIdxSteps.secondCoords_smul_integer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:59:27.192631+00:00
-- url     : https://prove2.me/theorems/c96a4848-9f7c-55ac-83b8-760124e7d6ef
-- title:
--   Mass Data Idx Steps: second Coords smul integer
-- statement:
--   The Mass Data Idx Steps construction uses the second Coords smul integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsSmulInteger.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsSmulInteger.lean#L32-L38

import Definitions.hex_f3.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsSub
import Definitions.hex_58.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsTensorSmul
import Definitions.hex_18.hex_24.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsSmulInteger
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
  MassDataIdxFrA
open scoped TensorProduct Pointwise
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))

theorem MassDataIdxSteps.secondCoords_smul_integer (c : OvA X p) (v : Fin X.B.I.n → TpX X p) :
    crd2 X p θ Q (c • v) = c • crd2 X p θ Q v := by sorry
