-- Prove2me | Theorems.hex_5d.hex_9e.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_atPl_tprod
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.atPl_tprod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:13:47.069679+00:00
-- url     : https://prove2.me/theorems/5d9eada8-9665-5bd8-a691-2eb141fccf12
-- title:
--   Cayley Transform Darboux: at Pl tprod
-- statement:
--   The Cayley Transform Darboux construction uses the at Pl tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L167-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L167-L175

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

theorem PositivityTheory.ThKG.CayleyTransformDarboux.atPl_tprod {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (w : ι) (L : Module.End ℂ (V w)) (y : ∀ i, V i) :
    atPl w L (PiTensorProduct.tprod ℂ y) = PiTensorProduct.tprod ℂ (Function.update y w (L (y w))) := by sorry
