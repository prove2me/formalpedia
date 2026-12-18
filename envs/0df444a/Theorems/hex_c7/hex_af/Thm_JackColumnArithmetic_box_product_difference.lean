-- Prove2me | Theorems.hex_c7.hex_af.Thm_JackColumnArithmetic_box_product_difference
-- name    : JackColumnArithmetic.box_product_difference
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T09:55:57.802128+00:00
-- url     : https://prove2.me/theorems/c7af8ffe-e03d-5b1b-bf8a-79f1877e33be
-- title:
--   Jack counterexample arithmetic — positive box-product difference for $(3,2)$ and $(3,1,1)$
-- statement:
--   For an integer $n\ge5$ and $1<\tau<2$, put $a=1/\tau$. The four boxes common to $(3,2)$ and $(3,1,1)$ give the factor
--   $$B=\frac1n\frac{1-a}{n+a}\frac{1-2a}{n+2a}\frac2{n-1}.$$
--   Then
--   $$B\frac{2-a}{n-1+a}-B\frac3{n-2}=\frac{2(n+1)(1-a)(2a-1)(1+a)}{n(n-1)(n-2)(n+a)(n+2a)(n-1+a)}>0.$$
--   This lemma covers the rational calculation in the Jack counterexample. Identifying the products with column coefficients and proving the source semiring sign restriction are separate steps.
-- source:
--   WadeDavis and Codex, A counterexample to the Jack semiring conjecture, section “Evaluating the target”, final displayed equation, https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/chen-khare-sahi-jack/PROOF.md (Chen–Khare–Sahi, Conjecture 4, equation (4.5)).

import Mathlib

theorem JackColumnArithmetic.box_product_difference (n : ℕ) (hn : 5 ≤ n) (τ : ℝ) (hl : 1 < τ) (hu : τ < 2) :
    let x : ℝ := n
    let a : ℝ := 1/τ
    let B := (1/x) * ((1-a)/(x+a)) * ((1-2*a)/(x+2*a)) * (2/(x-1))
    let D := B * ((2-a)/(x-1+a)) - B * (3/(x-2))
    D = 2*(x+1)*(1-a)*(2*a-1)*(1+a) / (x*(x-1)*(x-2)*(x+a)*(x+2*a)*(x-1+a)) ∧
      0 < D := by sorry
