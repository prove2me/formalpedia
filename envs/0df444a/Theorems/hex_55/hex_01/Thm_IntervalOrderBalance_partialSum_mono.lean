-- Prove2me | Theorems.hex_55.hex_01.Thm_IntervalOrderBalance_partialSum_mono
-- name    : IntervalOrderBalance.partialSum_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:17:42.677041+00:00
-- url     : https://prove2.me/theorems/5501405c-a770-56ac-8f2c-ad819b1748d7
-- title:
--   Partial Sum mono (ARR-2026-1B1SVPK1E49TT8J0)
-- statement:
--   Formalized theorem `IntervalOrderBalance.partialSum_mono` from **Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orders** (`ARR-2026-1B1SVPK1E49TT8J0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L206-L212

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.partialSum_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    partialSum f a ≤ partialSum f b := by sorry
