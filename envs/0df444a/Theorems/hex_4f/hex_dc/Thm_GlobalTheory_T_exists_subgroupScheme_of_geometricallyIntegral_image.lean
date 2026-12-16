-- Prove2me | Theorems.hex_4f.hex_dc.Thm_GlobalTheory_T_exists_subgroupScheme_of_geometricallyIntegral_image
-- name    : GlobalTheory.T.exists_subgroupScheme_of_geometricallyIntegral_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:37:05.01109+00:00
-- url     : https://prove2.me/theorems/4fdc95aa-7387-5c44-95c5-af0327bd7771
-- title:
--   T: exists subgroup Scheme of geometrically Integral image
-- statement:
--   The T construction uses the exists subgroup Scheme of geometrically Integral image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubgroupSchemeOfGeometricallyIntegralImageStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubgroupSchemeOfGeometricallyIntegralImageStatement.lean#L10-L11

import Mathlib
import Definitions.hex_bf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupSchemeOfGeometricallyIntegralImage
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_76.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupSchemeOfGeometricallyIntegralImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_subgroupScheme_of_geometricallyIntegral_image : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B) (Z : Over (Sp K)) (p : A.X ⟶ Z) (i : Z ⟶ B.X), p ≫ i = f.hom → Surjective p.left → IsClosedImmersion i.left → GeometricallyIntegral Z.hom → ∃ _ : GrpObj Z, IsMonHom p ∧ IsMonHom i := by sorry
