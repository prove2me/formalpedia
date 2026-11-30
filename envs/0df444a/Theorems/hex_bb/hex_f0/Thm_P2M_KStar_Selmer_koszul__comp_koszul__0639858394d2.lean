-- Prove2me | Theorems.hex_bb.hex_f0.Thm_P2M_KStar_Selmer_koszul__comp_koszul__0639858394d2
-- name    : P2M_KStar_Selmer_koszul__comp_koszul__0639858394d2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:18.040388+00:00
-- url     : https://prove2.me/theorems/bbf0c846-4505-522d-b99d-8be739715541
-- title:
--   P2 M KStar Selmer koszul  comp koszul  0639858394d2: P2 M KStar Selmer koszul  comp koszul  0639858394d2
-- statement:
--   The P2 M KStar Selmer koszul  comp koszul  0639858394d2 construction uses the P2 M KStar Selmer koszul  comp koszul  0639858394d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/H1cEqH1.lean#L162-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/H1cEqH1.lean#L162-L167

import Mathlib
import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem P2M_KStar_Selmer_koszul__comp_koszul__0639858394d2 (a b : M →ₗ[R] M) (h : a ∘ₗ b = b ∘ₗ a) :
    koszul₁ a b ∘ₗ koszul₀ a b = 0 := by sorry

alias «KStar».«Selmer».«koszul₁_comp_koszul₀» := P2M_KStar_Selmer_koszul__comp_koszul__0639858394d2
