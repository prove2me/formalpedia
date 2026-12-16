-- Prove2me | Theorems.hex_6d.hex_dd.Thm_Chemotaxis_Paper1_matched_fourPoint_quotient_abs_le
-- name    : Chemotaxis.Paper1.matched_fourPoint_quotient_abs_le
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:35.707299+00:00
-- url     : https://prove2.me/theorems/6ddd3eca-563f-56e2-a8ab-fcad6bc6e1f7
-- title:
--   Conditional bound for a matched four-point difference quotient
-- statement:
--   Let $M,L,K,D\ge 0$ be real constants, let $h\in\mathbb R\setminus\{0\}$ be a signed step, and let $a_1,a_2,b_1,b_2\in[0,M]$. Let $f\colon\mathbb R\to\mathbb R$ be differentiable at every point of $[0,M]$, including the endpoints, with derivative $f'$. Assume that $|f'(z)|\le L$ for every $z\in[0,M]$ and that $|f'(z)-f'(w)|\le K|z-w|$ for every $z,w\in[0,M]$. Assume also that the quotient of the base pair satisfies $|(b_2-b_1)/h|\le D$. Under these assumptions, the conditional estimate is
--   $$
--   \left|\frac{(f(a_2)-f(b_2))-(f(a_1)-f(b_1))}{h}\right|
--   \le (L+KM)\left|\frac{(a_2-b_2)-(a_1-b_1)}{h}\right|+KD|a_1-b_1|.
--   $$
--
--   The estimate controls the change in the difference of the two nonlinear values by the change in the input gap and a separate term proportional to the gap at the first pair. The bound on the base quotient enters only through the coefficient $KD$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityFourProfileReaction.lean, lines 10-171, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

open Filter MeasureTheory Set

theorem Chemotaxis.Paper1.matched_fourPoint_quotient_abs_le
    {f f' : ℝ → ℝ} {M L K DU h a2 b2 a1 b1 : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hK : 0 ≤ K) (hDU : 0 ≤ DU)
    (hh : h ≠ 0)
    (ha2 : a2 ∈ Set.Icc (0 : ℝ) M)
    (hb2 : b2 ∈ Set.Icc (0 : ℝ) M)
    (ha1 : a1 ∈ Set.Icc (0 : ℝ) M)
    (hb1 : b1 ∈ Set.Icc (0 : ℝ) M)
    (hder : ∀ z ∈ Set.Icc (0 : ℝ) M, HasDerivAt f (f' z) z)
    (hder_bound : ∀ z ∈ Set.Icc (0 : ℝ) M, |f' z| ≤ L)
    (hder_lip : ∀ z ∈ Set.Icc (0 : ℝ) M,
      ∀ w ∈ Set.Icc (0 : ℝ) M,
        |f' z - f' w| ≤ K * |z - w|)
    (hbase_quot : |(b2 - b1) / h| ≤ DU) :
    |((f a2 - f b2) - (f a1 - f b1)) / h| ≤
      (L + K * M) * |((a2 - b2) - (a1 - b1)) / h| +
        K * DU * |a1 - b1| := by sorry
