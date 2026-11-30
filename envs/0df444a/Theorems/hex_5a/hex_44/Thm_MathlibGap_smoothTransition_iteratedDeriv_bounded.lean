-- Prove2me | Theorems.hex_5a.hex_44.Thm_MathlibGap_smoothTransition_iteratedDeriv_bounded
-- name    : MathlibGap.smoothTransition_iteratedDeriv_bounded
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-27T18:35:36.022728+00:00
-- url     : https://prove2.me/theorems/5a446597-4575-4242-a35c-96cd40061ef9
-- title:
--   Every derivative of `Real.smoothTransition` is bounded
-- statement:
--   Let $\operatorname{sT}:\mathbb R\to\mathbb R$ be Mathlib's smooth transition function, which is $0$ on $(-\infty,0]$, $1$ on $[1,\infty)$ and $C^\infty$ everywhere. For every $j\ge0$ there is a constant $M_j$ with
--   $$\Big|\frac{d^j}{dx^j}\operatorname{sT}(x)\Big|\le M_j\qquad\text{for all }x\in\mathbb R.$$
--   The $j$-th derivative is continuous, so it is bounded on $[0,1]$, and it is constant off $[0,1]$.
-- source:
--   Mathlib's Real.smoothTransition (Mathlib.Analysis.SpecialFunctions.SmoothTransition). Formalized for Prove2Me, Lindelöf hypothesis mission, milestone 17 (fourth moment of zeta).

import Mathlib

namespace MathlibGap

theorem smoothTransition_iteratedDeriv_bounded (j : ℕ) :
    ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv j Real.smoothTransition x| ≤ M := by sorry

end MathlibGap
