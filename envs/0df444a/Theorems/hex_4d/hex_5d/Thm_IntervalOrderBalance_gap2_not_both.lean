-- Prove2me | Theorems.hex_4d.hex_5d.Thm_IntervalOrderBalance_gap2_not_both
-- name    : IntervalOrderBalance.gap2_not_both
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:17:04.188998+00:00
-- url     : https://prove2.me/theorems/4d5dd913-0366-5dd1-992a-9add47930f81
-- title:
--   Gap2 not both: Gap-2 dichotomy for inclusion-exclusion: in any transitive order, incomparable x, y
-- statement:
--   Gap-2 dichotomy for inclusion-exclusion: in any transitive order, incomparable x, y
--       admit no intermediate z with both x < z and z < y.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.gap2_not_both` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L56-L62

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.gap2_not_both {α : Type} (lt : α → α → Prop)
    (htrans : ∀ u v w, lt u v → lt v w → lt u w)
    {x y z : α} (hnxy : ¬ lt x y) :
    ¬ (lt x z ∧ lt z y) := by sorry
