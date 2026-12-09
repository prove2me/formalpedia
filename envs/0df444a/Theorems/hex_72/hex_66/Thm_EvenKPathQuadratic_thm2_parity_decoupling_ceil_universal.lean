-- Prove2me | Theorems.hex_72.hex_66.Thm_EvenKPathQuadratic_thm2_parity_decoupling_ceil_universal
-- name    : EvenKPathQuadratic.thm2_parity_decoupling_ceil_universal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:24:21.698852+00:00
-- url     : https://prove2.me/theorems/72663e02-3b26-51a2-b257-560ae01c4057
-- title:
--   Thm2 parity decoupling ceil universal: Universal parity-decoupling ceiling laws for ALL `r ≥ 1` and `d : Nat`:
-- statement:
--   Universal parity-decoupling ceiling laws for ALL `r ≥ 1` and `d : Nat`:
--   1. `⌈2d / (2r)⌉ = ⌈d / r⌉`;
--   2. `⌈(2d + 1) / (2r)⌉ = ⌈d / r⌉ + [r ∣ d]`;
--   3. `⌈(2d - 1) / (2r)⌉ = ⌈d / r⌉` (when `d ≥ 1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EvenKPathQuadratic.thm2_parity_decoupling_ceil_universal` from `src/lean/EvenKPathQuadraticCore.lean` (`ARR-2026-16T6MY70D68G3A3S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Even-k Secular Rank-2 Schur Reduction, Affine-Quadratic Determinant Law for All Even k-Paths D(P_n^k), Complete Factored Period-12 Classification of D", AIRR.SCIENCE record ARR-2026-16T6MY70D68G3A3S, https://airr.science/papers/ARR-2026-16T6MY70D68G3A3S/ â€” src/lean/EvenKPathQuadraticCore.lean#L79-L136

import Definitions.hex_bf.hex_db.Def_EvenKPathQuadraticCore_8G3A3S

open EvenKPathQuadratic

theorem EvenKPathQuadratic.thm2_parity_decoupling_ceil_universal (r d : Nat) (hr : r ≥ 1) :
    ((2 * d + 2 * r - 1) / (2 * r) = (d + r - 1) / r) ∧
    ((2 * d + 1 + 2 * r - 1) / (2 * r) = (d + r - 1) / r + if d % r = 0 then 1 else 0) ∧
    (d ≥ 1 → (2 * d - 1 + 2 * r - 1) / (2 * r) = (d + r - 1) / r) := by sorry
