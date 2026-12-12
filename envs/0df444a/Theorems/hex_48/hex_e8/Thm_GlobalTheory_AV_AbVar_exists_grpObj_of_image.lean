-- Prove2me | Theorems.hex_48.hex_e8.Thm_GlobalTheory_AV_AbVar_exists_grpObj_of_image
-- name    : GlobalTheory.AV.AbVar.exists_grpObj_of_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:18:13.563874+00:00
-- url     : https://prove2.me/theorems/48e8cf2f-0de2-583d-a5cb-e76ea569d481
-- title:
--   Ab Var: exists grp Obj of image
-- statement:
--   The Ab Var construction uses the exists grp Obj of image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubgroupSchemeOfGeometricallyIntegralImage.lean#L22-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSubgroupSchemeOfGeometricallyIntegralImage.lean#L22-L84

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_93.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftOfReducedOfSupport
import Definitions.hex_bf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubgroupSchemeOfGeometricallyIntegralImage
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
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.exists_grpObj_of_image :
    ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B) (Z : Over (Sp K)) (p : A.X ⟶ Z) (i : Z ⟶ B.X), p ≫ i = f.hom → Surjective p.left → IsClosedImmersion i.left → GeometricallyIntegral Z.hom → ∃ _ : GrpObj Z, IsMonHom p ∧ IsMonHom i := by sorry
