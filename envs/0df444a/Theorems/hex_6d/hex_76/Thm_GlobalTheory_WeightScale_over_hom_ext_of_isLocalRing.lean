-- Prove2me | Theorems.hex_6d.hex_76.Thm_GlobalTheory_WeightScale_over_hom_ext_of_isLocalRing
-- name    : GlobalTheory.WeightScale.over_hom_ext_of_isLocalRing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:16:47.425821+00:00
-- url     : https://prove2.me/theorems/6d7668d7-5d47-5cbb-968f-15908caa9051
-- title:
--   Weight Scale: over hom ext of is Local Ring
-- statement:
--   The Weight Scale construction uses the over hom ext of is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IrrelevantLeMapScaleGraded.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IrrelevantLeMapScaleGraded.lean#L108-L114

import Mathlib
import Definitions.hex_ff.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsUnimodularSolTriple
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtOfLocalRingPoints
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveFst
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrrelevantLeMapScaleGraded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
noncomputable section
open GlobalTheory GlobalTheory.WeightScale
open HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) {u : R} (hu : IsUnit u)
  (hW : curve u W = W)
omit hu hW

theorem GlobalTheory.WeightScale.over_hom_ext_of_isLocalRing {T Y : Over (Spec (.of R))} {f g : T ⟶ Y}
    (h : ∀ (A : Type) [CommRing A] [IsLocalRing A] [Algebra R A] (x : specOver R A ⟶ T),
      x ≫ f = x ≫ g) : f = g := by sorry
