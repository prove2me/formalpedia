-- Prove2me | Theorems.hex_c7.hex_8c.Thm_IntervalOrderBalance_rowDiagPrefix_ge
-- name    : IntervalOrderBalance.rowDiagPrefix_ge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:17:30.754477+00:00
-- url     : https://prove2.me/theorems/c78cf2dc-0db2-5333-a1e3-2dad20be9143
-- title:
--   Row Diag Prefix ge (ARR-2026-1B1SVPK1E49TT8J0)
-- statement:
--   Formalized theorem `IntervalOrderBalance.rowDiagPrefix_ge` from **Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orders** (`ARR-2026-1B1SVPK1E49TT8J0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L168-L179

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.rowDiagPrefix_ge (f : Nat → Nat) (n k : Nat)
    (h : ∀ i < k, f 0 * f n ≤ f i * f (n - i)) :
    k * (f 0 * f n) ≤ rowDiagPrefix f n k := by sorry
