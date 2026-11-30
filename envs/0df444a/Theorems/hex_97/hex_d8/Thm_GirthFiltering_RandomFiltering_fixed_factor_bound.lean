-- Prove2me | Theorems.hex_97.hex_d8.Thm_GirthFiltering_RandomFiltering_fixed_factor_bound
-- name    : GirthFiltering.RandomFiltering.fixed_factor_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:18.82716+00:00
-- url     : https://prove2.me/theorems/97d8d318-dadc-435f-9d47-946fb5da31e2
-- title:
--   Fixed-factor tuning bound
-- statement:
--   For every real $k>1$ and integers $n,m\ge1$,
--   $$(m+1)\bigl(8mn(2m+1)\bigr)^{1/(k-1)}\le 2\cdot 24^{1/(k-1)}\,m^{1+2/(k-1)}\,n^{1/(k-1)}.$$
--
--   With $s=\ln(8mn(2m+1))/(k-1)$ this turns the running time $O(me^s)$ into $O(m^{1+2/(k-1)}n^{1/(k-1)})$ for fixed $k$.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 3.3, p. 8 (bound $e^s m=O(m^{1+2/(k-1)}n^{1/(k-1)})$)

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem fixed_factor_bound (k : ℝ) (hk : 1 < k) (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    ((q : ℝ) + 1) * Real.rpow (sizeFactor n q) (1 / (k - 1)) ≤
      2 * Real.rpow 24 (1 / (k - 1)) * Real.rpow (q : ℝ) (1 + 2 / (k - 1)) *
        Real.rpow (n : ℝ) (1 / (k - 1)) := by sorry

end GirthFiltering.RandomFiltering
