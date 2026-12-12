-- Prove2me | Theorems.hex_d6.hex_6f.Thm_P2M_GlobalTheory_T_isFinite_of_surjective_of_dim_eq__bc5557d727ba
-- name    : P2M_GlobalTheory_T_isFinite_of_surjective_of_dim_eq__bc5557d727ba
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:40:09.298011+00:00
-- url     : https://prove2.me/theorems/d66f263c-e87f-568d-95a5-b545283959c1
-- title:
--   P2 M Global Theory T is Finite of surjective of dim eq  bc5557d727ba: P2 M Global Theory T is Finite of surjective of dim eq  bc5557d727ba
-- statement:
--   The P2 M Global Theory T is Finite of surjective of dim eq  bc5557d727ba construction uses the P2 M Global Theory T is Finite of surjective of dim eq  bc5557d727ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteOfSurjectiveOfDimEqStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteOfSurjectiveOfDimEqStatement.lean#L10-L11

import Mathlib
import Definitions.hex_10.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteOfSurjectiveOfDimEq
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_82.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteOfSurjectiveOfDimEqStatement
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

theorem P2M_GlobalTheory_T_isFinite_of_surjective_of_dim_eq__bc5557d727ba : ∀ (K : Type) [Field K] (A B : AbVar K) (f : A ⟶ B), A.dim = B.dim → Surjective f.hom.left → IsFinite f.hom.left := by sorry

alias «GlobalTheory».«T».«isFinite_of_surjective_of_dim_eq'» := P2M_GlobalTheory_T_isFinite_of_surjective_of_dim_eq__bc5557d727ba
