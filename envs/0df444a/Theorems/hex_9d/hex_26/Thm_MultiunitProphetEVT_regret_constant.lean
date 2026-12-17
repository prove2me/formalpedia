-- Prove2me | Theorems.hex_9d.hex_26.Thm_MultiunitProphetEVT_regret_constant
-- name    : MultiunitProphetEVT.regret_constant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:33:22.390623+00:00
-- url     : https://prove2.me/theorems/9d2651dd-6352-5583-8f8f-b6af550e91c9
-- title:
--   The regret constant $c_\gamma=\lim_k k^{\gamma}(\alpha_k-\beta_k)$ exists and is positive
-- statement:
--   Fix $\gamma\in(0,1)$. Let $\{v_k\}_{k\ge1}$ be the sequence of Theorem 3.1 ($v_1=1$, and $v_k-v_{k-1}$ is the unique positive root of $x^{1/\gamma}+v_{k-1}x^{1/\gamma-1}-1=0$), and let $\{w_k\}_{k\ge1}$ be the CE coefficients of (14): $w_1=(1-\gamma^2)^{-1}$ and $w_k=\frac{k}{k+\gamma}w_{k-1}+\frac1{k+\gamma}\frac{k^{1-\gamma}}{1-\gamma}$. With
--
--   $$\alpha_k=\frac{v_k}{(1-\gamma)^{\gamma}},\qquad \beta_k=w_k,$$
--
--   the limit
--
--   $$c_\gamma=\lim_{k\to\infty}k^{\gamma}\,(\alpha_k-\beta_k)$$
--
--   exists, is finite, and is strictly positive.
--
--   The numbers $\alpha_k$ and $\beta_k$ are the leading constants of $V^{dp}(n,k)$ and $V^{ce}(n,k)$ in units of $U(n)$ (Propositions 6.3 and 6.7). This lemma is the $k$-asymptotic step of Theorem 4.4. The paper proves existence of the limit through Lemmas B.5 and B.6, and infers $c_\gamma>0$ from numerical evidence (Figure 3); the statement here asserts positivity for every $\gamma\in(0,1)$.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Lemmas B.5 and B.6 and the proof of Theorem 4.4, pp. 9–11 (PDF 28–30), eqs. (49)–(54).

import Mathlib
import Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq
import Definitions.hex_ad.hex_20.Def_MultiunitProphetEVT_WSeq

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem regret_constant (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (hv : IsVSeq γ v) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun k : ℕ => (k : ℝ) ^ γ * (v k / (1 - γ) ^ γ - wSeq γ k)) atTop (nhds L) := by sorry

end MultiunitProphetEVT
