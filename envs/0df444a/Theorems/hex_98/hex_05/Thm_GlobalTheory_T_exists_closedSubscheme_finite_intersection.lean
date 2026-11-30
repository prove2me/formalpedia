-- Prove2me | Theorems.hex_98.hex_05.Thm_GlobalTheory_T_exists_closedSubscheme_finite_intersection
-- name    : GlobalTheory.T.exists_closedSubscheme_finite_intersection
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:53:37.608921+00:00
-- url     : https://prove2.me/theorems/9805bf3a-4ff2-4cd1-ac50-7f415600262f
-- title:
--   T: exists closed Subscheme finite intersection
-- statement:
--   The T construction uses the exists closed Subscheme finite intersection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedSubschemeFiniteIntersectionStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsClosedSubschemeFiniteIntersectionStatement.lean#L10-L11

import Mathlib
import Definitions.hex_e0.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeFiniteIntersection
import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_db.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClosedSubschemeFiniteIntersectionStatement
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
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_closedSubscheme_finite_intersection : ∀ (H : Scheme.{0}) (Idx : Type) [Finite Idx] (Z : Idx → Scheme.{0}) (i : ∀ k, Z k ⟶ H), (∀ k, IsClosedImmersion (i k)) → ∃ (Z₀ : Scheme.{0}) (i₀ : Z₀ ⟶ H), IsClosedImmersion i₀ ∧ ∀ (T : Scheme.{0}) (h : T ⟶ H), (∃ z, z ≫ i₀ = h) ↔ ∀ k, ∃ z, z ≫ i k = h := by sorry
