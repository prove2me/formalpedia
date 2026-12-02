-- Prove2me | Theorems.hex_65.hex_1f.Thm_HKOT23_GKKT_exponential_moment_of_tail
-- name    : HKOT23.GKKT.exponential_moment_of_tail
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T09:53:01.701169+00:00
-- url     : https://prove2.me/theorems/651f5b69-d025-5a24-af82-015dd2309710
-- title:
--   A uniform exponential moment from an exponential upper tail
-- statement:
--   Let $\mu$ be a probability measure and let $Y$ be a measurable nonnegative real function bounded above by a real constant $B$. Suppose that for every $t\ge0$,
--   $$\mu\{Y\ge t\}\le3e^{-t/4}.$$
--   Then
--   $$\int e^{Y/512}\,d\mu\le\frac{130}{127}.$$
--
--   This converts a scalar tail envelope into the explicit exponential-moment constant used in higher-moment estimates.
-- source:
--   Local proved source: [Solutions/HKOT23TailMoments.lean, lines 9–66](/home/krivi/internship/lean/Solutions/HKOT23TailMoments.lean:9) (source module Solutions.HKOT23TailMoments). Local supporting derivation for the GKKT20 uniform-POVM and projected least-squares analysis cited by HKOT23 Section 2.1 and Appendix C, https://arxiv.org/pdf/2302.14066v2.

import Mathlib
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open MeasureTheory Set

theorem HKOT23.GKKT.exponential_moment_of_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : ∀ x, 0 ≤ Y x)
    (hYm : Measurable Y) (B : ℝ) (hB : ∀ x, Y x ≤ B)
    (htail : ∀ t : ℝ, 0 ≤ t → μ.real {x | t ≤ Y x} ≤ 3*Real.exp (-t/4)) :
    (∫ x, Real.exp (Y x/512) ∂μ) ≤ 130/127 := by sorry
