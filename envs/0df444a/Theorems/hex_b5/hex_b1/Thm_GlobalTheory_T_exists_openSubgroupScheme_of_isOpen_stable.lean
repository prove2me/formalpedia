-- Prove2me | Theorems.hex_b5.hex_b1.Thm_GlobalTheory_T_exists_openSubgroupScheme_of_isOpen_stable
-- name    : GlobalTheory.T.exists_openSubgroupScheme_of_isOpen_stable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:39:44.292894+00:00
-- url     : https://prove2.me/theorems/b5b1f701-fab4-5db8-99ee-1eae7e20420d
-- title:
--   T: exists open Subgroup Scheme of is Open stable
-- statement:
--   The T construction uses the exists open Subgroup Scheme of is Open stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSubgroupSchemeOfIsOpenStableStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSubgroupSchemeOfIsOpenStableStatement.lean#L6-L7

import Mathlib
import Definitions.hex_30.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupSchemeOfIsOpenStable
import Definitions.hex_3c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupSchemeOfIsOpenStableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace TensorProduct
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_openSubgroupScheme_of_isOpen_stable : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (Z : Set G.left), IsOpen Z → (∀ s : S, (η[G]).left s ∈ Z) → (∀ w : (G ⊗ G).left, (fst G G).left w ∈ Z → (snd G G).left w ∈ Z → (μ[G]).left w ∈ Z) → (∀ y ∈ Z, (ι[G]).left y ∈ Z) → ∃ (G₀ : Over S) (_ : GrpObj G₀) (j : G₀ ⟶ G), IsMonHom j ∧ IsOpenImmersion j.left ∧ Set.range j.left = Z := by sorry
