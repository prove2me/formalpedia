-- Prove2me | Theorems.hex_9d.hex_61.Thm_AutobidInapprox_sbe_responsive_escape
-- name    : AutobidInapprox.sbe_responsive_escape
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:05:00.709345+00:00
-- url     : https://prove2.me/theorems/9d61ee18-657a-5d8d-9cd0-fafee5cd1859
-- title:
--   On the price-of-anarchy instance, responsive learning sequences approach OPT while all equilibria have welfare $1+\varepsilon$
-- statement:
--   Fix $0<\varepsilon<1$ and consider the instance with two autobidders and two items, values $v_{0\cdot}=(1,\varepsilon)$ and $v_{1\cdot}=(0,1)$, cap $M=2/\varepsilon$, and no reserve prices. On this instance every autobidding equilibrium has welfare exactly $1+\varepsilon$, while $\mathrm{OPT}=2$.
--
--   Let $0<\mu<1$, $\alpha,\beta\ge0$, $T\ge1$ and $0<\theta\le1$. Consider the constant sequence in which, in every round,
--
--   - the multipliers are $m=(1/\varepsilon,\,1)$, so both autobidders bid exactly $1$ on item $1$;
--   - autobidder $0$ receives item $0$ and a $\theta$-fraction of item $1$, and autobidder $1$ receives the remaining $(1-\theta)$-fraction of item $1$.
--
--   Then this sequence is an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7, with the constant $c>0$ chosen for the sequence), and its average welfare is
--
--   $$
--   \frac1T\sum_{t=1}^T\mathrm{Wel}(x^{(t)})=2-\theta(1-\varepsilon).
--   $$
--
--   Letting $\theta\to0$, the best welfare of responsive learning sequences on this instance is $\mathrm{OPT}=2$, although every autobidding equilibrium has welfare $1+\varepsilon$. Autobidder $0$ keeps a bounded value-to-payment ratio $r=(1+\theta\varepsilon)/\theta$ by paying a little each round. Item 3 of Definition 4.7 then only requires its multiplier to reach $(1+cs)\,m_{\mathrm{safe},0}$ for $s\le r-1$, which a small enough $c$ allows at multiplier $1/\varepsilon<M$. This complements the observation that a per-sequence choice of $c$ weakens the responsiveness requirement.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definitions 4.6-4.7 (pp. 20-21), Proposition 2.6 (p. 7)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Responsive learning sequences can be nearly welfare-optimal where every equilibrium is not**
(Definition 4.7 with its constant `c > 0` chosen per sequence, arXiv:2602.09110v1, p. 21). For
`0 < ε < 1` consider two autobidders and two items with values `(1, ε)` and `(0, 1)`, cap `M = 2/ε`
and no reserve prices; every autobidding equilibrium of this instance has welfare `1 + ε`, while the
optimal welfare is `2`. Nevertheless, for every `0 < μ < 1`, `α, β ≥ 0`, `T ≥ 1` and `0 < θ ≤ 1`, the
constant sequence with multipliers `(1/ε, 1)`, in which autobidder `0` receives item `0` and a
`θ`-fraction of item `1`, is an `(α, β, μ)`-approximate responsive learning sequence with average
welfare `2 − θ(1 − ε)`. -/
theorem sbe_responsive_escape (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (μ : ℝ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (T : ℕ) (hT : 1 ≤ T) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    let I : Instance (Fin 2) (Fin 2) :=
      { val := ![![1, ε], ![0, 1]], M := 2 / ε, reserve := fun _ => 0, signal := fun _ _ => 0 }
    I.IsResponsive T α β μ (fun _ => ![1 / ε, 1]) (fun _ => ![![1, θ], ![0, 1 - θ]]) ∧
      I.seqWelfare T (fun _ => ![![1, θ], ![0, 1 - θ]]) = 2 - θ * (1 - ε) := by
  sorry

end AutobidInapprox
