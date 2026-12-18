-- Prove2me | Theorems.hex_aa.hex_82.Thm_AnonPricingLarge_triangle_pay
-- name    : AnonPricingLarge.triangle_pay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:55:34.308366+00:00
-- url     : https://prove2.me/theorems/aa829372-5efd-5904-9db5-681cc9525911
-- title:
--   Interim revenue upper bound for one triangular bidder
-- statement:
--   Let $X(t)\in[0,1]$ and $P(t)$ be the interim allocation and payment at report $t\ge0$. Suppose truthful reporting maximizes utility at every nonnegative type and $P(0)\le0$. For a triangular marginal with monopoly revenue $r>0$ and atom probability $q\in[0,1]$, assume the payment is integrable. Then
--   $$\mathbb E[P(V)]\le\begin{cases}rX(r/q),&q>0,\\ r,&q=0.\end{cases}$$
--   This bounds the revenue contribution by the positive virtual surplus at the atom, including the limiting equal-revenue case.
-- source:
--   Y. Jin and Y. Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Lemma 1 and its proof, p. 8, and footnote 2 on the zero-quantile case.

import Definitions.hex_01.hex_75.Def_AnonPricingLarge_triLaw
open MeasureTheory AnonPricingLarge

theorem AnonPricingLarge.triangle_pay (r q : ℝ) (hr : 0 < r) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (X P : ℝ → ℝ) (hX : ∀ t, 0 ≤ t → 0 ≤ X t ∧ X t ≤ 1)
    (hIC : ∀ t v, 0 ≤ t → 0 ≤ v → t*X v-P v ≤ t*X t-P t)
    (hIR : P 0 ≤ 0) (hi : Integrable P (triLaw r q)) :
    (∫ t, P t ∂triLaw r q) ≤ if q = 0 then r else r * X (r/q) := by sorry
