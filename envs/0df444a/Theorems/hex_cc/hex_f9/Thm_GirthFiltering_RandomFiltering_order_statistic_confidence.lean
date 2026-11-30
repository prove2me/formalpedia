-- Prove2me | Theorems.hex_cc.hex_f9.Thm_GirthFiltering_RandomFiltering_order_statistic_confidence
-- name    : GirthFiltering.RandomFiltering.order_statistic_confidence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:16.114214+00:00
-- url     : https://prove2.me/theorems/ccf900ed-ab42-58de-8561-26fb9d5087ff
-- title:
--   Chernoff bound for the selected order statistic
-- statement:
--   Let $T$ be a measurable extended-real random variable on a probability space, let $s\in\mathbb R$, and let $a,b$ be extended reals with
--   $$\Pr[T\ge a]\ge e^{-s},\qquad \Pr[T>b]\le e^{-s}/4.$$
--   Draw $N$ independent copies $T_1,\dots,T_N$ and let $1\le r\le N$ with $Ne^{-s}/2\le r<Ne^{-s}/2+1$. Then the event
--   $$\#\{j:T_j\ge a\}\ge r\quad\text{and}\quad\#\{j:T_j>b\}<r$$
--   is measurable and has probability at least $1-2\exp(-Ne^{-s}/12)$.
--
--   On this event the $r$-th largest sample lies in $[a,b]$; this is the multiplicative Chernoff step of Section 3.2.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 3.2, p. 7 (Chernoff step for the $\lceil Ne^{-s}/2\rceil$-th largest sample)

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem order_statistic_confidence {Ω : Type*} [MeasurableSpace Ω]
    (ν : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure ν]
    (T : Ω → EReal) (hT : Measurable T) (s : ℝ) (N r : ℕ)
    (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hrlo : (N : ℝ) * Real.exp (-s) / 2 ≤ r) (hrhi : (r : ℝ) < N * Real.exp (-s) / 2 + 1)
    (a b : EReal)
    (ha : ENNReal.ofReal (Real.exp (-s)) ≤ ν {x | a ≤ T x})
    (hb : ν {x | b < T x} ≤ ENNReal.ofReal (Real.exp (-s) / 4)) :
    MeasurableSet {ω : Fin N → Ω | r ≤ (Finset.univ.filter (fun j => a ≤ T (ω j))).card ∧
        (Finset.univ.filter (fun j => b < T (ω j))).card < r} ∧
    ENNReal.ofReal (1 - 2 * Real.exp (-(N : ℝ) * Real.exp (-s) / 12)) ≤
      MeasureTheory.Measure.pi (fun _ : Fin N => ν)
        {ω | r ≤ (Finset.univ.filter (fun j => a ≤ T (ω j))).card ∧
          (Finset.univ.filter (fun j => b < T (ω j))).card < r} := by sorry

end GirthFiltering.RandomFiltering
