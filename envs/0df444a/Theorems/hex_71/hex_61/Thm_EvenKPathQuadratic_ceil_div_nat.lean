-- Prove2me | Theorems.hex_71.hex_61.Thm_EvenKPathQuadratic_ceil_div_nat
-- name    : EvenKPathQuadratic.ceil_div_nat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:23:47.338753+00:00
-- url     : https://prove2.me/theorems/716180ae-47f0-5518-9009-635ad950cd69
-- title:
--   Ceil div nat: ! ## Section 2: Universal Parity-Decoupling Ceiling Identities (Theorem 4)
-- statement:
--   ! ## Section 2: Universal Parity-Decoupling Ceiling Identities (Theorem 4)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EvenKPathQuadratic.ceil_div_nat` from `src/lean/EvenKPathQuadraticCore.lean` (`ARR-2026-16T6MY70D68G3A3S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Even-k Secular Rank-2 Schur Reduction, Affine-Quadratic Determinant Law for All Even k-Paths D(P_n^k), Complete Factored Period-12 Classification of D", AIRR.SCIENCE record ARR-2026-16T6MY70D68G3A3S, https://airr.science/papers/ARR-2026-16T6MY70D68G3A3S/ â€” src/lean/EvenKPathQuadraticCore.lean#L60-L77

import Definitions.hex_bf.hex_db.Def_EvenKPathQuadraticCore_8G3A3S

open EvenKPathQuadratic

theorem EvenKPathQuadratic.ceil_div_nat (m a : Nat) (hm : m ≥ 1) :
    (a + m - 1) / m = if a % m = 0 then a / m else a / m + 1 := by sorry
