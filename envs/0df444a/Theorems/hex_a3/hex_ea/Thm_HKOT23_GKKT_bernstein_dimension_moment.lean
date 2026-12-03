-- Prove2me | Theorems.hex_a3.hex_ea.Thm_HKOT23_GKKT_bernstein_dimension_moment
-- name    : HKOT23.GKKT.bernstein_dimension_moment
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:06.64471+00:00
-- url     : https://prove2.me/theorems/a3eae6cc-e2ae-53d2-8941-49d1b3c1aeea
-- title:
--   Even moments from a dimension-dependent Bernstein tail
-- statement:
--   Let $\mu$ be a probability measure and $R$ a measurable nonnegative real function bounded above by a real constant $B$. Let $n,p\in\mathbb N$ with $n>0$ and $p\le n$, and let $a\ge320n$. Suppose, for every $r\ge0$,
--   $$\mu\{R>r\}\le81^n\exp\bigl(-a\min(r^2,r)\bigr).$$
--   Then
--   $$\int R^{2p}\,d\mu\le2\left(\frac{320n}{a}\right)^p.$$
--
--   This converts the dimension-dependent operator Bernstein envelope into the even-moment estimate required for comparison with approximate Haar ensembles.
-- source:
--   Local proved source: [Solutions/HKOT23TailMoments.lean, lines 230–254](/home/krivi/internship/lean/Solutions/HKOT23TailMoments.lean:230) (source module Solutions.HKOT23TailMoments). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
import Theorems.hex_89.hex_1c.Thm_HKOT23_GKKT_scaled_envelope_moment
import Theorems.hex_39.hex_06.Thm_HKOT23_GKKT_shifted_bernstein_exponential
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open MeasureTheory Set

theorem HKOT23.GKKT.bernstein_dimension_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω → ℝ) (hR : ∀ x, 0 ≤ R x) (hRm : Measurable R)
    (B : ℝ) (hB : ∀ x, R x ≤ B) (n p : ℕ) (hn : 0 < n) (hp : p ≤ n)
    (a : ℝ) (ha : 320*(n:ℝ) ≤ a)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {x | r < R x} ≤
      (81:ℝ)^n*Real.exp (-a*min (r^2) r)) :
    (∫ x, (R x)^(2*p) ∂μ) ≤ 2*(320*(n:ℝ)/a)^p := by sorry
