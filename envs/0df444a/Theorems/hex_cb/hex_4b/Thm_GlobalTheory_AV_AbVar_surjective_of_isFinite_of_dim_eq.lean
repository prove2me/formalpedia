-- Prove2me | Theorems.hex_cb.hex_4b.Thm_GlobalTheory_AV_AbVar_surjective_of_isFinite_of_dim_eq
-- name    : GlobalTheory.AV.AbVar.surjective_of_isFinite_of_dim_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:59:32.309056+00:00
-- url     : https://prove2.me/theorems/cb4b9180-9d5d-52b1-8e35-d034a2304b4a
-- title:
--   Ab Var: surjective of is Finite of dim eq
-- statement:
--   The Ab Var construction uses the surjective of is Finite of dim eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveOfIsFiniteOfDimEqAbelianVarietyHom.lean#L13-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectiveOfIsFiniteOfDimEqAbelianVarietyHom.lean#L13-L54

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_6c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIsIntegralNoetherianCompactStatement
import Definitions.hex_8b.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopologicalKrullDimEqDimStatement
import Definitions.hex_8e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfIsFiniteOfDimEqAbelianVarietyHom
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

theorem GlobalTheory.AV.AbVar.surjective_of_isFinite_of_dim_eq : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B),
    A.dim = B.dim → IsFinite f.hom.left → Surjective f.hom.left := by sorry
