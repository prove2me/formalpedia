-- Prove2me | Theorems.hex_d7.hex_16.Thm_MassDataIdxSteps_secondCoords_mul_GL
-- name    : MassDataIdxSteps.secondCoords_mul_GL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:25:59.430948+00:00
-- url     : https://prove2.me/theorems/d7163db0-6c63-5ac9-bdaa-beac5f62f114
-- title:
--   Mass Data Idx Steps: second Coords mul GL
-- statement:
--   The Mass Data Idx Steps construction uses the second Coords mul GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulGL.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/SecondCoordsMulGL.lean#L69-L73

import Definitions.hex_ff.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGlOfLeftInv
import Definitions.hex_f7.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FrAIntReindex
import Definitions.hex_eb.hex_4a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondCoordsMulGL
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

theorem MassDataIdxSteps.secondCoords_mul_GL (c : GL (IdxD D) (OvA X p)) (v : Fin X.B.I.n → TpX X p) :
    crd2 X p θ (Q * glK (OvA X p) c) v =
      ((glK (OvA X p) c : GL (IdxD D) (FpX X p)) : Matrix (IdxD D) (IdxD D) (FpX X p))ᵀ *ᵥ crd2 X p θ Q v := by sorry
