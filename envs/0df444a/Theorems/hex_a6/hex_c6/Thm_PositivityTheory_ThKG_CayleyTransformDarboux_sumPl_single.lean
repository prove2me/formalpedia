-- Prove2me | Theorems.hex_a6.hex_c6.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_sumPl_single
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.sumPl_single
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:56:13.22115+00:00
-- url     : https://prove2.me/theorems/a6c6e8ff-a653-5355-837d-7c58b1302123
-- title:
--   Cayley Transform Darboux: sum Pl single
-- statement:
--   The Cayley Transform Darboux construction uses the sum Pl single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L178-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L178-L185

import Definitions.hex_40.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ShiftLow
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal Polynomial
open scoped TensorProduct
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {r s : ℕ}
open GlobalTheory.RealLift

theorem PositivityTheory.ThKG.CayleyTransformDarboux.sumPl_single {ι : Type} [Fintype ι] [DecidableEq ι] {P : Type} [AddCommGroup P] [Module ℂ P]
    (aP : ι → Mat r s →ₗ[ℂ] Module.End ℂ P) (w : ι) (Y : Mat r s) (y : ι → P) :
    sumPl (V := fun _ => P) (fun i => aP i ((Pi.single w Y : ι → Mat r s) i)) (PiTensorProduct.tprod ℂ y) =
      PiTensorProduct.tprod ℂ (Function.update y w (aP w Y (y w))) := by sorry
