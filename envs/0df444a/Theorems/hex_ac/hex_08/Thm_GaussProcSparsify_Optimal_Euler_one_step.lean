-- Prove2me | Theorems.hex_ac.hex_08.Thm_GaussProcSparsify_Optimal_Euler_one_step
-- name    : GaussProcSparsify.Optimal.Euler.one_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:44.845557+00:00
-- url     : https://prove2.me/theorems/ac08c7fa-f12c-59d8-9e3b-9df9c4c334bf
-- title:
--   One Euler step of the shift ODE moves the softmax by at most $h\varepsilon+O(h^2)$ in $L^2$
-- statement:
--   One explicit Euler step of the shift ODE (14) of Lemma 11 (PDF pp. 13–16) moves the softmax by at most $h\varepsilon$ in $L^2(\gamma_n)$, up to a second-order error.
--
--   Fix a finite nonempty index set $I$, $\beta>0$, $\varepsilon\ge0$ and $D\ge0$. There is a constant $B$ (depending only on $n,|I|,\beta,\varepsilon,D$) such that the following holds. Let $p_i,u_i\in\mathbb R^n$ and $\alpha_i\in\mathbb R$ ($i\in I$) with $\|u_i\|_2\le\varepsilon$ and $\|p_i-p_r\|_2\le D$ for all $i,r$, let $m_i$ be the drift (tilted mean of $g\cdot u_i$ under the softmax weight $\omega_i$ of the pieces $g\cdot p_r+\alpha_r$), and let $0\le h\le1$. With $\operatorname{lse}_\beta(x)=\frac1\beta\log\sum_i e^{\beta x_i}$,
--   $$\Big\|\operatorname{lse}_\beta\big(g\cdot(p_i-hu_i)+\alpha_i+h\,m_i\big)_{i}-\operatorname{lse}_\beta\big(g\cdot p_i+\alpha_i\big)_{i}\Big\|_{L^2(\gamma_n)}\;\le\;h\varepsilon+h^2B .$$
--
--   The first-order term is the bound $\|\tfrac{d}{d\theta}H_\theta\|_{L^2}\le\varepsilon$ of equation (12), obtained from Jensen's inequality (17)–(19) and the Brascamp–Lieb bound $\operatorname{Var}_{\mu_t}(g\cdot u_t)\le\|u_t\|^2$ (Step 4, PDF p. 16). Summing over $K$ steps of size $h=1/K$ replaces the absolutely continuous ODE solution and the $L^2$-valued fundamental theorem of calculus (11).
-- source:
--   Nadimpalli, Optimal Sparsification of Gaussian Processes (STOC 2027 #163), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/163.pdf, PDF pp. 14-16, proof of Lemma 11, eqs. (12), (14)-(19)

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler

open MeasureTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

theorem GaussProcSparsify.Optimal.Euler.one_step {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (β ε D : ℝ) (hβ : 0 < β) (hε : 0 ≤ ε) (hD : 0 ≤ D) :
    ∃ B : ℝ, ∀ (p u : ι → Vec n) (α : ι → ℝ), (∀ i, ‖u i‖ ≤ ε) → (∀ i r, ‖p i - p r‖ ≤ D) →
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 →
        eLpNorm (fun g => lse β (fun i => inner ℝ g (p i - h • u i) + (α i + h * drift β p α u i)) -
            lse β (fun i => inner ℝ g (p i) + α i)) 2 (gaussian n) ≤
          ENNReal.ofReal (h * ε + h ^ 2 * B) := by sorry
