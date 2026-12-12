-- Prove2me | Theorems.hex_8b.hex_2f.Thm_IntervalOrderBalance_iv_up_subset
-- name    : IntervalOrderBalance.iv_up_subset
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:16:54.131238+00:00
-- url     : https://prove2.me/theorems/8b2fcce8-dbbd-5adf-a13f-03129f826f83
-- title:
--   Iv up subset: Up-set inclusion under right-endpoint ordering: b.2 <= a.2 implies U(a) subset U(b)
-- statement:
--   Up-set inclusion under right-endpoint ordering: b.2 <= a.2 implies U(a) subset U(b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.iv_up_subset` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L41-L44

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.iv_up_subset {a b z : Int × Int} (hr : b.2 ≤ a.2) (haz : ivLt a z) :
    ivLt b z := by sorry
