-- Prove2me | Theorems.hex_bf.hex_42.Thm_GlobalTheory_T_exists_algHom_extend_ringHom_of_span_eq_top_of_finrank_eq
-- name    : GlobalTheory.T.exists_algHom_extend_ringHom_of_span_eq_top_of_finrank_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:19:38.447535+00:00
-- url     : https://prove2.me/theorems/bf4207f4-50e3-4917-92da-22902761512e
-- title:
--   T: exists alg Hom extend ring Hom of span eq top of finrank eq
-- statement:
--   The T construction uses the exists alg Hom extend ring Hom of span eq top of finrank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomExtendsAlgHomOfSpanOfFinrankEqStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomExtendsAlgHomOfSpanOfFinrankEqStatement.lean#L5-L6

import Mathlib
import Definitions.hex_48.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtendsAlgHomOfSpanOfFinrankEq
import Mathlib
import Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtendsAlgHomOfSpanOfFinrankEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_algHom_extend_ringHom_of_span_eq_top_of_finrank_eq : ∀ (O : Type) [Ring O] [Module.Free ℤ O] [Module.Finite ℤ O] (A : Type) [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] (B : Type) [Ring B] [Algebra ℂ B] (φ : O →+* A) (ρ : O →+* B), Submodule.span ℂ (Set.range φ) = ⊤ → Module.finrank ℂ A = Module.finrank ℤ O → ∃ σ : A →ₐ[ℂ] B, ∀ x, σ (φ x) = ρ x := by sorry
