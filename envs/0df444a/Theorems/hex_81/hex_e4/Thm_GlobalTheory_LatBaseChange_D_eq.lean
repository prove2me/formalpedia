-- Prove2me | Theorems.hex_81.hex_e4.Thm_GlobalTheory_LatBaseChange_D_eq
-- name    : GlobalTheory.LatBaseChange.D_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:26.281803+00:00
-- url     : https://prove2.me/theorems/81e46e74-e2dd-5dc9-882f-ff9802e825ce
-- title:
--   Lat Base Change: D eq
-- statement:
--   The Lat Base Change construction uses the D eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsAlongFlatExtension.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeDescendsAlongFlatExtension.lean#L37-L60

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

theorem GlobalTheory.LatBaseChange.D_eq (hreg : IsSMulRegular B (algebraMap A B f))
    (hinj : ∀ (a : A) (y : B), algebraMap A B a = algebraMap A B f * y → ∃ b, a = f * b)
    (a a' : L) (y y' : Fin h → B)
    (he : piMap (algebraMap A B) (Fin h) a + algebraMap A B f • y =
      piMap (algebraMap A B) (Fin h) a' + algebraMap A B f • y') :
    D hN hL a y = D hN hL a' y' := by sorry
