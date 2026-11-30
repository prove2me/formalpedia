-- Prove2me | Theorems.hex_ca.hex_68.Thm_P2M_KStar_Selmer_length_add_of_exact__a604a417fade
-- name    : P2M_KStar_Selmer_length_add_of_exact__a604a417fade
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:50:08.086803+00:00
-- url     : https://prove2.me/theorems/ca682747-8682-5479-af0f-5e70994afc3a
-- title:
--   P2 M KStar Selmer length add of exact  a604a417fade: P2 M KStar Selmer length add of exact  a604a417fade
-- statement:
--   The P2 M KStar Selmer length add of exact  a604a417fade construction uses the P2 M KStar Selmer length add of exact  a604a417fade property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthExact.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthExact.lean#L10-L29

import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
import Definitions.hex_a5.hex_0b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_LengthExact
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
variable {R : Type*} [Ring R] {A B C D : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

theorem P2M_KStar_Selmer_length_add_of_exact__a604a417fade (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hh : Function.Surjective h) :
    Module.length R A + Module.length R C = Module.length R B + Module.length R D := by sorry

alias «KStar».«Selmer».«length_add_of_exact₄» := P2M_KStar_Selmer_length_add_of_exact__a604a417fade
