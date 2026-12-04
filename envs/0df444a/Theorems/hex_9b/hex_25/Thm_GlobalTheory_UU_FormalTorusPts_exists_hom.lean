-- Prove2me | Theorems.hex_9b.hex_25.Thm_GlobalTheory_UU_FormalTorusPts_exists_hom
-- name    : GlobalTheory.UU.FormalTorusPts.exists_hom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:45:43.318164+00:00
-- url     : https://prove2.me/theorems/9b2591c2-5954-51f1-977b-d53484155bd1
-- title:
--   Formal Torus Pts: exists hom
-- statement:
--   The Formal Torus Pts construction uses the exists hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsFormalTorusPointsSemiAbelianModel.lean#L140-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsFormalTorusPointsSemiAbelianModel.lean#L140-L192

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_9d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFormalTorusPointsSemiAbelianModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.FormalTorusPts
variable {R : Type} [CommRing R] (I : Ideal R) (W : Type) [CommRing W] [Algebra R W]
variable {X : Type} [AddCommGroup X] {W}
variable {G : Over (Spec (CommRingCat.of R))}
  (i : ∀ e, splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) X ⟶ thickObj R I e G)

theorem GlobalTheory.UU.FormalTorusPts.exists_hom [GrpObj G] [IsLocalRing W] [IsAdicComplete (I.map (algebraMap R W)) W]
    (hi : ∀ e, TorusCompat (thickTrans R I e) (thickMap R I e G) (i e) (i (e + 1)))
    (hm : ∀ e, IsMonHom (i e)) (hmono : ∀ e, Mono (i e)) :
    ∃ ι' : (Multiplicative X →* Wˣ) →* (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R W))) ⟶ G),
      Function.Injective ι' ∧ ∀ (x : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R W))) ⟶ G)
        (a : Multiplicative X →* Wˣ), x = ι' a ↔
        ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ Spec (CommRingCat.of W)) (τ : Z ⟶ (splitTorus _ X).left),
          τ ≫ (splitTorus (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))) X).hom ≫ thick R I e =
            r ≫ Spec.map (CommRingCat.ofHom (algebraMap R W)) →
          (∀ χ, τ.appTop.hom (charUnit _ X χ).val = scal r (a (Multiplicative.ofAdd χ)).val) →
          τ ≫ (i e).left ≫ pullback.fst G.hom (thick R I e) = r ≫ x.left := by sorry
