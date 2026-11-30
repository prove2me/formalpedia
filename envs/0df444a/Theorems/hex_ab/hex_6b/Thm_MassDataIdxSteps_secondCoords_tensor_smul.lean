-- Prove2me | Theorems.hex_ab.hex_6b.Thm_MassDataIdxSteps_secondCoords_tensor_smul
-- name    : MassDataIdxSteps.secondCoords_tensor_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:38:42.286142+00:00
-- url     : https://prove2.me/theorems/ab6b9bd3-95bc-5b11-a1f3-78ad1befbd71
-- title:
--   Mass Data Idx Steps: second Coords tensor smul
-- statement:
--   The Mass Data Idx Steps construction uses the second Coords tensor smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsTensorSmul.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsTensorSmul.lean#L36-L43

import Definitions.hex_20.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstCoordsMulVec
import Definitions.hex_58.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsTensorSmul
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
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))

theorem MassDataIdxSteps.secondCoords_tensor_smul (t : TpX X p) (v : Fin X.B.I.n → TpX X p) :
    crd2 X p θ Q (t • v) = (θ t).2 • crd2 X p θ Q v := by sorry
