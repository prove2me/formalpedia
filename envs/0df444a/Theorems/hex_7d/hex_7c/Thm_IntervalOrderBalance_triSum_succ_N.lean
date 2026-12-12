-- Prove2me | Theorems.hex_7d.hex_7c.Thm_IntervalOrderBalance_triSum_succ_N
-- name    : IntervalOrderBalance.triSum_succ_N
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:17:36.893001+00:00
-- url     : https://prove2.me/theorems/7d7c0043-29dc-5f10-94ea-8e28cbd2db94
-- title:
--   Tri Sum succ N (ARR-2026-1B1SVPK1E49TT8J0)
-- statement:
--   Formalized theorem `IntervalOrderBalance.triSum_succ_N` from **Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orders** (`ARR-2026-1B1SVPK1E49TT8J0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L181-L190

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.triSum_succ_N (f : Nat → Nat) (N k : Nat) (hk : k ≤ N) :
    triSum f (N + 1) k = triSum f N k + rowDiagPrefix f N k := by sorry
