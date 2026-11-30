-- Prove2me | Theorems.hex_b7.hex_22.Thm_GlobalTheory_T_finite_type_subrepresentation_exists
-- name    : GlobalTheory.T.finite_type_subrepresentation_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:26:56.236561+00:00
-- url     : https://prove2.me/theorems/b7228ed9-c65b-41a8-a887-a941b9ca9c6e
-- title:
--   T: finite type subrepresentation exists
-- statement:
--   The T construction uses the finite type subrepresentation exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeSubrepresentationExistsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeSubrepresentationExistsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_de.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeSubrepresentationExists
import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_fb.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeSubrepresentationExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_type_subrepresentation_exists : ∀ (G : Type) [Group G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (h1 : (1 : G) ∈ K) (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D) (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ), (∀ i, b i ∈ D) → (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) → ∃ W : Submodule (MonoidAlgebra ℂ (subK K h1 hmul)) (repD ρ D K h1 hmul hst).asModule, ∀ u, u ∈ W ↔ (((repD ρ D K h1 hmul hst).asModuleEquiv u : D) : V) ∈ Submodule.span ℂ (Set.range b) := by sorry
