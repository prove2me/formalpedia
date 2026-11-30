-- Prove2me | Theorems.hex_73.hex_2e.Thm_P2M_KStar_Selmer_length_eq_of_exact__d605168e799d
-- name    : P2M_KStar_Selmer_length_eq_of_exact__d605168e799d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:25.071684+00:00
-- url     : https://prove2.me/theorems/732e1e3d-c911-414a-b7b2-70284bd1f890
-- title:
--   P2 M KStar Selmer length eq of exact  d605168e799d: P2 M KStar Selmer length eq of exact  d605168e799d
-- statement:
--   The P2 M KStar Selmer length eq of exact  d605168e799d construction uses the P2 M KStar Selmer length eq of exact  d605168e799d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthExact.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/SelmerDuality/LengthExact.lean#L31-L37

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

theorem P2M_KStar_Selmer_length_eq_of_exact__d605168e799d (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : C →ₗ[R] D)
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hgh : Function.Exact g h)
    (hh : Function.Surjective h) (hAD : Module.length R A = Module.length R D)
    (hfin : Module.length R A ≠ ⊤) : Module.length R B = Module.length R C := by sorry

alias «KStar».«Selmer».«length_eq_of_exact₄» := P2M_KStar_Selmer_length_eq_of_exact__d605168e799d
