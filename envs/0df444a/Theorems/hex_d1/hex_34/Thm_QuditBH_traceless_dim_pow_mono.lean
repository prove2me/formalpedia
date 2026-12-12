-- Prove2me | Theorems.hex_d1.hex_34.Thm_QuditBH_traceless_dim_pow_mono
-- name    : QuditBH.traceless_dim_pow_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:58:42.472516+00:00
-- url     : https://prove2.me/theorems/d134d2b5-078a-5586-981e-601c64f6dcbc
-- title:
--   Traceless dim pow mono: Monotonicity of `(K^2 - 1)^k <= (K^2 - 1)^d` for all support sizes `k <= d` and `K >= 2`
-- statement:
--   Monotonicity of `(K^2 - 1)^k <= (K^2 - 1)^d` for all support sizes `k <= d` and `K >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.traceless_dim_pow_mono` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L30-L36

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.traceless_dim_pow_mono (K k d : Nat) (hK : 2 <= K) (hkd : k <= d) :
    (K * K - 1) ^ k <= (K * K - 1) ^ d := by sorry
