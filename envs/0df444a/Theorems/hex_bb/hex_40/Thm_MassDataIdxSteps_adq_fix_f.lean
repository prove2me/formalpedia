-- Prove2me | Theorems.hex_bb.hex_40.Thm_MassDataIdxSteps_adq_fix_f
-- name    : MassDataIdxSteps.adq_fix_f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T17:05:17.220127+00:00
-- url     : https://prove2.me/theorems/bb406051-4f87-5657-9047-f907a84c1fc6
-- title:
--   Mass Data Idx Steps: adq fix f
-- statement:
--   The Mass Data Idx Steps construction uses the adq fix f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/AdqHRRatV.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/AdqHRRatV.lean#L49-L54

import Definitions.hex_6f.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_MatRMulMatC
import Definitions.hex_64.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ParabolicImageOfBasisAdapted
import Definitions.hex_f9.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_InGMulInt
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_20.hex_9d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_AdqHRRatV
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
  MassDataIdxFrA MassDataIdxAdA PIW.MassDataColumns
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word) (p : TypX X)
  (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p) (Q : GL (IdxD D) (FpX X p))

theorem MassDataIdxSteps.adq_fix_f (b : Fin D.R.rS) :
    adqM X hb u p *ᵥ ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (crdOf X.B.I X.ιE X.bas (X.fY b)) =
      ratV (F := X.B.I.F) (Fv X.B.I.F p.1) (crdOf X.B.I X.ιE X.bas (X.fY b)) := by sorry
