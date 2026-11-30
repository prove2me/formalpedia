-- Prove2me | Theorems.hex_c3.hex_a7.Thm_P2M_GlobalTheory_T_exists_tensorInduction_char__e4f68af5ed48
-- name    : P2M_GlobalTheory_T_exists_tensorInduction_char__e4f68af5ed48
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:12.538487+00:00
-- url     : https://prove2.me/theorems/c3a703bf-9043-5fd2-9d13-dbb6afa30552
-- title:
--   P2 M Global Theory T exists tensor Induction char  e4f68af5ed48: P2 M Global Theory T exists tensor Induction char  e4f68af5ed48
-- statement:
--   The P2 M Global Theory T exists tensor Induction char  e4f68af5ed48 construction uses the P2 M Global Theory T exists tensor Induction char  e4f68af5ed48 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorInductionCharStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorInductionCharStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorInductionChar
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_60.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorInductionCharStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_tensorInduction_char__e4f68af5ed48 : ∀ (G Γ : Type) [Group G] [Finite G] [Group Γ] [Fintype Γ] (φ : Γ →* MulAut G) (s : Γ), (∀ t : Γ, t ∈ Subgroup.zpowers s) → ∀ χ : G → ℂ, IsChar ℂ ℂ χ → ∃ X : G ⋊[φ] Γ → ℂ, IsChar ℂ ℂ X ∧ (∀ g, X (inl g) = ∏ t : Γ, χ (φ t g)) ∧ ∀ δ, X (inl δ * inr s) = χ (nrmG φ s (Nat.card Γ) δ) := by sorry

alias «GlobalTheory».«T».«exists_tensorInduction_char'» := P2M_GlobalTheory_T_exists_tensorInduction_char__e4f68af5ed48
