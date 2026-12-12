-- Prove2me | Theorems.hex_bc.hex_0d.Thm_IntervalOrderBalance_triSlack_mono
-- name    : IntervalOrderBalance.triSlack_mono
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:17:48.542675+00:00
-- url     : https://prove2.me/theorems/bc0df0fd-6c68-5232-a733-237c456955a6
-- title:
--   Tri Slack mono (ARR-2026-1B1SVPK1E49TT8J0)
-- statement:
--   Formalized theorem `IntervalOrderBalance.triSlack_mono` from **Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orders** (`ARR-2026-1B1SVPK1E49TT8J0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L266-L272

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.triSlack_mono (m a0 : Nat) {r s : Nat} (h : r ≤ s) :
    triSlack m a0 r ≤ triSlack m a0 s := by sorry
