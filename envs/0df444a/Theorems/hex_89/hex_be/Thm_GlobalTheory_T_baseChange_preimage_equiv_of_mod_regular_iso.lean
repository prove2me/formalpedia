-- Prove2me | Theorems.hex_89.hex_be.Thm_GlobalTheory_T_baseChange_preimage_equiv_of_mod_regular_iso
-- name    : GlobalTheory.T.baseChange_preimage_equiv_of_mod_regular_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:45:17.325892+00:00
-- url     : https://prove2.me/theorems/89bede6f-ac02-5e6f-a4a8-5bac56316e2d
-- title:
--   T: base Change preimage equiv of mod regular iso
-- statement:
--   The T construction uses the base Change preimage equiv of mod regular iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsAlongFlatExtensionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsAlongFlatExtensionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ea.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsAlongFlatExtension
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsAlongFlatExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct GlobalTheory.PerfdLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.baseChange_preimage_equiv_of_mod_regular_iso : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (f : A) (h : ℕ) (N : Submodule B (Fin h → B)) (L : Submodule A (Fin h → A)), IsSMulRegular B (algebraMap A B f) → (∀ x : B, ∃ (a : A) (y : B), x = algebraMap A B a + algebraMap A B f * y) → (∀ (a : A) (y : B), algebraMap A B a = algebraMap A B f * y → ∃ b, a = f * b) → (∀ y : Fin h → B, algebraMap A B f • y ∈ N) → (∀ x : Fin h → A, x ∈ L ↔ piMap (algebraMap A B) (Fin h) x ∈ N) → Nonempty (TensorProduct A B L ≃ₗ[B] N) := by sorry
