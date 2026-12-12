-- Prove2me | Theorems.hex_cb.hex_3e.Thm_IntervalOrderBalance_triSlack_full
-- name    : IntervalOrderBalance.triSlack_full
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:17:54.704374+00:00
-- url     : https://prove2.me/theorems/cb3e33fd-345e-518e-b0f2-e23696bc3d82
-- title:
--   Tri Slack full (ARR-2026-1B1SVPK1E49TT8J0)
-- statement:
--   Formalized theorem `IntervalOrderBalance.triSlack_full` from **Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orders** (`ARR-2026-1B1SVPK1E49TT8J0`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L274-L293

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.triSlack_full (m a0 : Nat) : triSlack m a0 m = m * (m - 1) * a0 := by sorry
