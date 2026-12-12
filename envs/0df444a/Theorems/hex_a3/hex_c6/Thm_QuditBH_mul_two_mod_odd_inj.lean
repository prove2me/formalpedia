-- Prove2me | Theorems.hex_a3.hex_c6.Thm_QuditBH_mul_two_mod_odd_inj
-- name    : QuditBH.mul_two_mod_odd_inj
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:56:04.53418+00:00
-- url     : https://prove2.me/theorems/a3c629f4-3ba0-5890-8e2c-5f1f0d6ad87d
-- title:
--   Mul two mod odd inj: Helper: cancellation of multiplication by 2 modulo an odd modulus `2r + 1`
-- statement:
--   Helper: cancellation of multiplication by 2 modulo an odd modulus `2r + 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.mul_two_mod_odd_inj` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L76-L94

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.mul_two_mod_odd_inj (r a b : Nat)
    (ha : a < 2 * r + 1) (hb : b < 2 * r + 1)
    (h : (2 * a) % (2 * r + 1) = (2 * b) % (2 * r + 1)) : a = b := by sorry
