-- Prove2me | Theorems.hex_c5.hex_43.Thm_PiNormality_geometric_orbit_equidistributed
-- name    : PiNormality.geometric_orbit_equidistributed
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-14T05:19:29.893666+00:00
-- url     : https://prove2.me/theorems/c5436bca-331d-5565-8616-564705047f85
-- title:
--   Equidistribution of the geometric orbits of pi (open conjecture)
-- statement:
--   Let $b\ge 2$ be an integer. For every pair of real numbers $a,c$ with $0\le a\le c\le1$, conjecturally
--   $$
--   \lim_{N\to\infty}\frac{1}{N}\#\{0\le k<N: a\le\{\pi b^k\}<c\}=c-a,
--   $$
--   where $\{y\}=y-\lfloor y\rfloor$ is the fractional part. Thus the geometric orbit of $\pi$ is conjectured to be uniformly distributed modulo one, for every integer base.
--
--   This is the standard equidistribution formulation of the open absolute-normality conjecture for $\pi$, via Wall's criterion. It is an equivalent formulation of that conjecture, not a new established property of $\pi$ and not an easier theorem supplied by irrationality. The purpose is to expose an interval-distribution interface for future analytic arguments. The case $a=c$ asserts the trivial zero frequency of the empty interval.
--
--   **Formalization Note** `Int.fract` is the real fractional part and `Set.Ico` includes its left endpoint and excludes its right endpoint. Counting starts at $k=0$; changing finitely many initial terms does not affect the limiting frequency.
-- source:
--   Open pi-normality conjecture, https://prove2.me/theorems/99f45873-6b28-4041-9f96-eb1b270555d3, expressed via Wall's criterion: Y. Bugeaud, Distribution Modulo One and Diophantine Approximation (2012), Section 4.3, Theorem 4.14 and equation (4.13), printed pp. 89-90, https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf . That theorem establishes the equivalence for a general real number; it does not prove the pi instance. The k=0 convention is a finite shift of the source's indexing.

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

open Filter Topology

namespace PiNormality

theorem geometric_orbit_equidistributed (b : ℕ) (hb : 2 ≤ b)
    (a c : ℝ) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) :
    Filter.Tendsto (fun n : ℕ =>
      (((Finset.range n).filter (fun k =>
        Int.fract (Real.pi * (b : ℝ) ^ k) ∈ Set.Ico a c)).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (c - a)) := by
  sorry

end PiNormality
