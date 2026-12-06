-- Prove2me | Theorems.hex_d5.hex_d2.Thm_TaoToy_coefficient_bound
-- name    : TaoToy.coefficient_bound
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T02:08:17.876264+00:00
-- url     : https://prove2.me/theorems/d5d295c2-d3c3-5519-9288-4d43e3cb6ede
-- title:
--   Tao's toy proposition: one-sided bounds on long windows bound every coefficient
-- statement:
--   Let $N\ge 0$, complex coefficients $c_1,\dots,c_N$ and real frequencies $\xi_1,\dots,\xi_N$, and put $f(t)=\sum_{j} c_j e^{i\xi_j t}$ for real $t$. Assume the frequencies are **distinct** and **strictly positive**, $\xi_j>0$. Let $A\in\mathbb R$ and let $[y_n,\,y_n+l_n]$, $n=0,1,2,\dots$, be intervals whose lengths satisfy $l_n\to\infty$. If
--   $$
--   \operatorname{Re} f(t)\le A\qquad\text{for all } n \text{ and all } t\in[y_n,\,y_n+l_n],
--   $$
--   then
--   $$
--   |c_j|\le 4A\qquad\text{for every } j .
--   $$
--
--   This is the toy proposition posted by **Terence Tao** on the GRH Polymath Zulip ([link](https://rh-polymath.zulipchat.com/#narrow/channel/658554-Extensions-of-the-proof/topic/Bypassing.20the.20Riemann.20zeta.20function.20to.20prove.20the.20error.20term/near/643621035)), in the form patched there (frequencies must be positive), with the explicit constant $4$ obtained from his sketch: on a long window the mean of $\operatorname{Re} f$ tends to $0$ (no zero mode), so the mean of $|\operatorname{Re} f|=2(\operatorname{Re} f)^+-\operatorname{Re} f$ is at most $2A+o(1)$, and $c_j/2$ is the limit of the mean of $\operatorname{Re} f(t)\,e^{-i\xi_j t}$. The constant $4$ is not claimed to be sharp (for $f(t)=e^{it}$ one has $|c_1|=1=A$). In particular the hypotheses force $A\ge 0$.
-- source:
--   Terence Tao, GRH Polymath Zulip, channel 'Extensions of the proof', topic 'Bypassing the Riemann zeta function to prove the error term', messages 643621035 (proposition), 643625130 (correction), 643705431 (patch: frequencies positive), Dec 2026. https://rh-polymath.zulipchat.com/#narrow/channel/658554-Extensions-of-the-proof/topic/Bypassing.20the.20Riemann.20zeta.20function.20to.20prove.20the.20error.20term/near/643621035 . Explicit constant 4 derived from Tao's sketch.

import Mathlib

theorem TaoToy.coefficient_bound (N : ℕ) (c : Fin N → ℂ) (ξ : Fin N → ℝ) (hinj : Function.Injective ξ)
    (hpos : ∀ j, 0 < ξ j) (A : ℝ) (y l : ℕ → ℝ) (hl : Filter.Tendsto l Filter.atTop Filter.atTop)
    (hA : ∀ n, ∀ t ∈ Set.Icc (y n) (y n + l n),
      (∑ j, c j * Complex.exp (ξ j * t * Complex.I)).re ≤ A) :
    ∀ j, ‖c j‖ ≤ 4 * A := by sorry
