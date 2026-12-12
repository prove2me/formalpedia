-- Prove2me | Theorems.hex_92.hex_10.Thm_IntervalOrderBalance_left_packing_uv_identity
-- name    : IntervalOrderBalance.left_packing_uv_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:18:03.76929+00:00
-- url     : https://prove2.me/theorems/92100615-d2f0-5888-bf45-5d285524411e
-- title:
--   Left packing uv identity: Algebraic identity for zero-loss quadratic left-packing:
-- statement:
--   Algebraic identity for zero-loss quadratic left-packing:
--       2*m*a0*P - m*(m-1)*a0^2 - P*(P + a0) = (m*a0 - P) * (P + a0 - m*a0).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.left_packing_uv_identity` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L341-L364

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.left_packing_uv_identity (a0 P m : Int) :
    2 * m * a0 * P - m * (m - 1) * a0 * a0 - P * (P + a0) =
    (m * a0 - P) * (P + a0 - m * a0) := by sorry
