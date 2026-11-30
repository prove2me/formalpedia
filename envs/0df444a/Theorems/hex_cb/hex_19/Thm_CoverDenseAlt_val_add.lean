-- Prove2me | Theorems.hex_cb.hex_19.Thm_CoverDenseAlt_val_add
-- name    : CoverDenseAlt.val_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:39:30.259005+00:00
-- url     : https://prove2.me/theorems/cb19c5f4-7b0e-59e2-98bb-a161012655dd
-- title:
--   Cover Dense Alt: val add
-- statement:
--   The Cover Dense Alt construction uses the val add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SquareZeroDeformationAdditivity.lean#L110-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/SquareZeroDeformationAdditivity.lean#L110-L287

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_3c.hex_20.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TopLePreimageOfEpsFibreSndComp
import Definitions.hex_62.hex_55.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SquareZeroDeformationAdditivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open CoverDenseAlt

theorem CoverDenseAlt.val_add {S : Scheme.{0}} {G : Over S} [GrpObj G] {A : Type} [CommRing A] (a : Sp A ⟶ S) {J : Ideal A}
    (hJ : J ^ 2 = ⊥) {U : S.Opens} (hU : IsAffineOpen U) (ha : ⊤ ≤ a ⁻¹ᵁ U) {W : G.left.Opens}
    (hW : IsAffineOpen W) (ho : ⊤ ≤ (1 : Over.mk a ⟶ G).left ⁻¹ᵁ W) (x y : Over.mk a ⟶ G)
    (ex : spMap (Ideal.Quotient.mk J) ≫ x.left = spMap (Ideal.Quotient.mk J) ≫ (1 : Over.mk a ⟶ G).left)
    (ey : spMap (Ideal.Quotient.mk J) ≫ y.left = spMap (Ideal.Quotient.mk J) ≫ (1 : Over.mk a ⟶ G).left)
    (V : G.left.Opens) (hx : ⊤ ≤ x.left ⁻¹ᵁ V) (hy : ⊤ ≤ y.left ⁻¹ᵁ V) (hxy : ⊤ ≤ (x * y).left ⁻¹ᵁ V)
    (h1 : ⊤ ≤ (1 : Over.mk a ⟶ G).left ⁻¹ᵁ V) (f : Γ(G.left, V)) :
    val (A := A) (x * y).left V hxy f + val (A := A) (1 : Over.mk a ⟶ G).left V h1 f =
      val (A := A) x.left V hx f + val (A := A) y.left V hy f := by sorry
