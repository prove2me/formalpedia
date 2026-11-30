-- Prove2me | Theorems.hex_81.hex_36.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_frame_iff_33f56ce12463
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_frame_iff_33f56ce12463
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:59.68103+00:00
-- url     : https://prove2.me/theorems/81365d49-5441-5b69-9fe2-b1802e2b9aa8
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles frame iff 33f56ce12463: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles fram
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles frame iff 33f56ce12463 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Model Glue Bundles frame iff 33f56ce12463 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L209-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean#L209-L269

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
variable (X : Scheme.{0}) (S : Finset Nat.Primes)

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_frame_iff_33f56ce12463 :
    GlueFrame (GroundTheory.Heights₂.Heights.Model.invOpen (toSpecZ X)
        (GroundTheory.Heights₂.Heights.Model.primeProd S))
      (fun p : S => GroundTheory.Heights₂.Heights.Model.baseChange (toSpecZ X) (ZLoc p))
      (fun p => GroundTheory.Heights₂.Heights.Model.baseChangeMap (toSpecZ X) (ZLoc p))
      (GroundTheory.Heights₂.Heights.Model.toInvOpen (toSpecZ X) ℚ
        (GroundTheory.Heights₂.Heights.Model.primeProd S)
        (GroundTheory.Heights₂.Heights.Model.isUnit_intCast_rat _
          (GroundTheory.Heights₂.Heights.Model.primeProd_ne_zero S)))
      (fun p => GroundTheory.Heights₂.Heights.Model.ratToLoc (toSpecZ X) p)
      (fun p => (GroundTheory.Heights₂.Heights.Model.toInvOpen_ι _ _ _ _).trans
        (GroundTheory.Heights₂.Heights.Model.ratToLoc_baseChangeMap _ p).symm) ↔
    GlueFrame (invOpen X (primeProd S)) (fun p : S => atP X p) (fun p => atPTo X p)
      (genRes X (primeProd S)) (fun p => (genOpen X (primeProd S)).ι ≫ genToAtP X p)
      (fun p => glue_square X (primeProd S) p) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Model».«GlueBundles».«frame_iff» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_GlueBundles_frame_iff_33f56ce12463
