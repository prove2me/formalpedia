-- Prove2me | Theorems.hex_d6.hex_16.Thm_IntervalOrderBalance_sumDiags_eq_triSum
-- name    : IntervalOrderBalance.sumDiags_eq_triSum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:19:16.462521+00:00
-- url     : https://prove2.me/theorems/d616ba41-74b8-556f-b4e9-6ac21ffa72c4
-- title:
--   Sum Diags eq tri Sum (ARR-2026-1B1SVPK1E49TT8J0)
-- statement:
--   Formalized theorem `IntervalOrderBalance.sumDiags_eq_triSum` from **Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orders** (`ARR-2026-1B1SVPK1E49TT8J0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L192-L204

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.sumDiags_eq_triSum (f : Nat → Nat) (N : Nat) :
    sumDiags f N = triSum f N N := by sorry
