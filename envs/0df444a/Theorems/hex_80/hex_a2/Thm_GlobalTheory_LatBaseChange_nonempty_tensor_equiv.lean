-- Prove2me | Theorems.hex_80.hex_a2.Thm_GlobalTheory_LatBaseChange_nonempty_tensor_equiv
-- name    : GlobalTheory.LatBaseChange.nonempty_tensor_equiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:34.186296+00:00
-- url     : https://prove2.me/theorems/80a23d1e-a3f2-5e24-96b0-23c51ea813d9
-- title:
--   Lat Base Change: nonempty tensor equiv
-- statement:
--   The Lat Base Change construction uses the nonempty tensor equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsAlongFlatExtension.lean#L64-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsAlongFlatExtension.lean#L64-L137

import Mathlib
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
import Definitions.hex_ea.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeDescendsAlongFlatExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open TensorProduct GlobalTheory.PerfdLat
open GlobalTheory GlobalTheory.LatBaseChange
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {f : A} {h : ℕ}
  {N : Submodule B (Fin h → B)} {L : Submodule A (Fin h → A)}
variable (hN : ∀ y : Fin h → B, algebraMap A B f • y ∈ N)
  (hL : ∀ x : Fin h → A, x ∈ L ↔ piMap (algebraMap A B) (Fin h) x ∈ N)
include hN hL
omit hN hL

theorem GlobalTheory.LatBaseChange.nonempty_tensor_equiv : ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (f : A) (h : ℕ)
    (N : Submodule B (Fin h → B)) (L : Submodule A (Fin h → A)), IsSMulRegular B (algebraMap A B f) →
    (∀ x : B, ∃ (a : A) (y : B), x = algebraMap A B a + algebraMap A B f * y) →
    (∀ (a : A) (y : B), algebraMap A B a = algebraMap A B f * y → ∃ b, a = f * b) →
    (∀ y : Fin h → B, algebraMap A B f • y ∈ N) →
    (∀ x : Fin h → A, x ∈ L ↔ piMap (algebraMap A B) (Fin h) x ∈ N) → Nonempty (TensorProduct A B L ≃ₗ[B] N) := by sorry
