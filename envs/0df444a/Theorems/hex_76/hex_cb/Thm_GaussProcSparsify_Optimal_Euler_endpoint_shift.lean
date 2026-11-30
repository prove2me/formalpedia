-- Prove2me | Theorems.hex_76.hex_cb.Thm_GaussProcSparsify_Optimal_Euler_endpoint_shift
-- name    : GaussProcSparsify.Optimal.Euler.endpoint_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:41:46.332736+00:00
-- url     : https://prove2.me/theorems/76cb23ac-6151-5ee7-afc8-0784b59f69d6
-- title:
--   Endpoint form of Lemma 11: good final shifts
-- statement:
--   This is the endpoint content of Lemma 11 (PDF p. 14): good final shifts exist.
--
--   Let $I$ be a finite nonempty index set, $t_i,u_i\in\mathbb R^n$ with $\|u_i\|_2\le\varepsilon$ for all $i\in I$ ($\varepsilon>0$), and $\beta>0$. Then there are real numbers $(b_i)_{i\in I}$ with $b_i=0$ whenever $u_i=0$, such that
--   $$\left\|\;\frac1\beta\log\sum_{i\in I}e^{\beta(g\cdot(t_i-u_i)+b_i)}\;-\;\frac1\beta\log\sum_{i\in I}e^{\beta\,g\cdot t_i}\;\right\|_{L^2(\gamma_n)}\le\varepsilon .$$
--
--   In Lemma 11, $u_t=t-\Pi(t)$, so $t-u_t=\Pi(t)$, and $b_t=a_t(1)$; the two softmaxes are $H_1$ and $H_0$ of (10). The condition $b_i=0$ when $u_i=0$ is the fixed-point property used on PDF p. 19 to make the final shifts $c_s$ nonnegative.
-- source:
--   Nadimpalli, Optimal Sparsification of Gaussian Processes (STOC 2027 #163), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/163.pdf, PDF p. 14, Lemma 11 and PDF p. 19 (fixed-point property)

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler

open MeasureTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

theorem GaussProcSparsify.Optimal.Euler.endpoint_shift {n : ℕ} {ι : Type} [Fintype ι] [Nonempty ι]
    (t u : ι → Vec n) (ε : ℝ) (hε : 0 < ε) (hu : ∀ i, ‖u i‖ ≤ ε) (β : ℝ) (hβ : 0 < β) :
    ∃ b : ι → ℝ, (∀ i, u i = 0 → b i = 0) ∧
      eLpNorm (fun g => lse β (fun i => inner ℝ g (t i - u i) + b i) -
          lse β (fun i => inner ℝ g (t i))) 2 (gaussian n) ≤ ENNReal.ofReal ε := by sorry
