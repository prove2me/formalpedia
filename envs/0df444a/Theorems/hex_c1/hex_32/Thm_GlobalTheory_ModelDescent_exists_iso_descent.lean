-- Prove2me | Theorems.hex_c1.hex_32.Thm_GlobalTheory_ModelDescent_exists_iso_descent
-- name    : GlobalTheory.ModelDescent.exists_iso_descent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:09:22.276976+00:00
-- url     : https://prove2.me/theorems/c132baff-76e3-5924-8900-6ca0364e3be2
-- title:
--   Model Descent: exists iso descent
-- statement:
--   The Model Descent construction uses the exists iso descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SmConnModelDescends.lean#L169-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SmConnModelDescends.lean#L169-L193

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_a5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmConnModelDescends
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.ModelDescent

theorem GlobalTheory.ModelDescent.exists_iso_descent {R₀ K C : Type} [CommRing R₀] [CommRing K] [Field C] (a : R₀ →+* C) (b : K →+* C)
    (G₀ : Over (Sp R₀)) [GrpObj G₀] [Smooth G₀.hom] [IsSeparated G₀.hom] [QuasiCompact G₀.hom]
    (A : Over (Sp K)) [GrpObj A] [Smooth A.hom] [IsSeparated A.hom] (X : Over (Sp C)) [GrpObj X]
    (π : X.left ⟶ G₀.left) (φ : X.left ⟶ A.left) (hπ : IsGrpPullback X G₀ (spMap a) π)
    (hφ : IsGrpPullback X A (spMap b) φ) :
    ∃ S : Finset C, ∀ (L : Type) [Field L] (i : L →+* C) (a' : R₀ →+* L) (b' : K →+* L),
      i.comp a' = a → i.comp b' = b → (∀ x ∈ S, x ∈ i.range) →
      ∀ (H : Over (Sp L)) [GrpObj H] (π₁ : H.left ⟶ G₀.left), IsGrpPullback H G₀ (spMap a') π₁ →
        ∃ e : H ≅ (Over.pullback (spMap b')).obj A, IsMonHom e.hom := by sorry
