-- Prove2me | Theorems.hex_90.hex_b0.Thm_FiniteFreeRootGaps_ratio_contraction_upper_int
-- name    : FiniteFreeRootGaps.ratio_contraction_upper_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:12:55.953553+00:00
-- url     : https://prove2.me/theorems/90b067c5-69c0-5559-8953-56bbfe03d591
-- title:
--   Ratio contraction upper int: Theorem 3(b) Part 3: Core multiplicative ratio contraction in cleared-denominator integer form!
-- statement:
--   Theorem 3(b) Part 3: Core multiplicative ratio contraction in cleared-denominator integer form!
--       Let a1 = p1/q1, b1 = r1/s1, a2 = p2/q2, b2 = r2/s2 in (0, 1), and let M = Mn/Md >= 1
--       satisfy R1 = (1-a1)/(1-b1) <= M and R2 = (1-a2)/(1-b2) <= M.
--       Then R12 = (1 - a1*a2)/(1 - b1*b2) <= M!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeRootGaps.ratio_contraction_upper_int` from `src/lean/FiniteFreeRootGapsCore.lean` (`ARR-2026-05GATB396D94PAR7`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Root-Gap Dynamics: Universal Marcel Riesz Monotonicity, Sharp Degree-3-to-4 Euclidean and Hyperbolic Pythagorean Transitions, and Exact Heat-Flow Co", AIRR.SCIENCE record ARR-2026-05GATB396D94PAR7, https://airr.science/papers/ARR-2026-05GATB396D94PAR7/ (DOI: 10.5281/zenodo.24641774) — src/lean/FiniteFreeRootGapsCore.lean#L269-L345

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem FiniteFreeRootGaps.ratio_contraction_upper_int
    (p1 q1 r1 s1 p2 q2 r2 s2 Mn Md : Int)
    (hp1 : 0 < p1) (hpq1 : p1 < q1) (hr1 : 0 < r1) (hrs1 : r1 < s1)
    (hp2 : 0 < p2) (hpq2 : p2 < q2) (hr2 : 0 < r2) (hrs2 : r2 < s2)
    (hMd : 0 < Md) (hM1 : Md ≤ Mn)
    (hR1 : Md * (q1 - p1) * s1 ≤ Mn * (s1 - r1) * q1)
    (hR2 : Md * (q2 - p2) * s2 ≤ Mn * (s2 - r2) * q2) :
    Md * (q1 * q2 - p1 * p2) * (s1 * s2) ≤ Mn * (s1 * s2 - r1 * r2) * (q1 * q2) := by sorry
