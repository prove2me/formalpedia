-- Prove2me | Theorems.hex_5c.hex_19.Thm_LateralTheory_E_PointEvaluationWitness_eZ
-- name    : LateralTheory.E.PointEvaluationWitness.eZ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:26.315147+00:00
-- url     : https://prove2.me/theorems/5c19a934-2681-5787-9cc8-e5ecedb45f5a
-- title:
--   Point Evaluation Witness: e Z
-- statement:
--   The Point Evaluation Witness construction uses the e Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointEvaluationWitness.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PointEvaluationWitness.lean#L51-L56

import Definitions.hex_5a.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ClosedLift
import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeZeroPf
import Definitions.hex_49.hex_d6.Def_Development_EtaleCohomology_EtaleSheaves_PointEvaluationWitness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PointEvaluationWitness
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.SecondDegreeKilling LateralTheory.E.LeafPtWPf
variable {B W Y : Scheme.{0}} (ι : W ⟶ B) [IsClosedImmersion ι] (p : Y ⟶ B) {A : Type} [CommRing A] [IsLocalRing A]
  (s : Sp A ⟶ B)

theorem LateralTheory.E.PointEvaluationWitness.eZ : pullback.fst (prS p ι s ≫ pullback.snd p s) (rA A) ≫ pullback.snd (pullback.snd p s ≫ s) ι ≫ ι =
    pullback.snd (prS p ι s ≫ pullback.snd p s) (rA A) ≫ rA A ≫ s := by sorry
