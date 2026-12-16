-- Prove2me | Theorems.hex_8f.hex_41.Thm_Chemotaxis_Paper1_PaperLemma_4_2_paperWaveOperator_of_conditions_proof
-- name    : Chemotaxis.Paper1.PaperLemma_4_2_paperWaveOperator_of_conditions_proof
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:22:21.233908+00:00
-- url     : https://prove2.me/theorems/8f414bb7-022e-5c89-b41e-b31caf67d14d
-- title:
--   Conditional exponential lower barrier for a frozen chemotaxis wave operator
-- statement:
--   Let $m$, $\alpha$, and $\gamma$ be real exponents with $m\ge 1$, $\alpha\ge 1$, and $\gamma\ge 1$, governing the chemotactic flux, logistic damping, and elliptic source, respectively. Let the real chemotactic coefficient $\chi$ satisfy $\chi\le 0$, and assume $\alpha\le m+\gamma-1$. Choose real decay rates $\kappa$ and $\widetilde\kappa$, a real wave speed $c$, and a real upper bound $M$ satisfying
--   $$
--   0<\kappa<1,\qquad \kappa<\widetilde\kappa\le \min\bigl\{(1+\alpha)\kappa,\,m\kappa+\tfrac12,\,1\bigr\},\qquad c=\kappa+\kappa^{-1},\qquad M\ge 1.
--   $$
--   Define the threshold constant $K$ by
--   $$
--   K=\bigl[m(\widetilde\kappa+\kappa)+1\bigr]
--   \begin{cases}
--   M^\gamma+\tfrac34 & \text{if }\gamma\kappa=1,\\
--   \dfrac{1}{1-\gamma^2\kappa^2} & \text{if }\gamma\kappa<1,\\
--   \dfrac{M^\gamma(\gamma^2\kappa^2-1)+\gamma\kappa}{\gamma^2\kappa^2-1} & \text{if }\gamma\kappa>1.
--   \end{cases}
--   $$
--   Choose a real barrier amplitude $D$ satisfying the strict threshold inequality and the separate lower bound
--   $$
--   D>\frac{1+|\chi|K}{c\widetilde\kappa-\widetilde\kappa^2-1},\qquad D\ge 1.
--   $$
--   The corrected formulation makes both amplitude requirements explicit, including $D\ge 1$.
--
--   For every bounded continuous function $u$ from $\mathbb R$ to $\mathbb R$ satisfying $0\le u(x)\le\min\{M,e^{-\kappa x}\}$ at every $x\in\mathbb R$, let $V$ be the frozen elliptic field defined on the full real line by
--   $$
--   V(x)=\frac12\int_{\mathbb R}e^{-|x-y|}u(y)^\gamma\,dy,
--   $$
--   where $y$ is the integration variable and $x$ is the spatial coordinate. Define the exponential lower barrier $W(x)=e^{-\kappa x}-D e^{-\widetilde\kappa x}$ and its zero $x_-=(\log D)/(\widetilde\kappa-\kappa)$. Under these conditions, $W$ is a conditional subsolution for the wave operator with $V$ held fixed. With primes denoting derivatives in $x$, the pointwise conclusion is
--   $$
--   W''(x)+cW'(x)-\chi m W(x)^{m-1}V'(x)W'(x)
--   +W(x)\Bigl[1-\chi W(x)^{m-1}V(x)-\bigl(W(x)^\alpha-\chi W(x)^{m+\gamma-1}\bigr)\Bigr]\ge 0
--   \qquad\text{for every }x\in(x_-,\infty).
--   $$
--
--   The estimate supplies the lower-barrier inequality for each admissible frozen profile on the open half-line where $W$ is positive. It asserts no operator inequality at $x_-$ or to its left.
--
--   See also Shen (arXiv 2605.04401v1), Lemma 4.2, PDF p. 27.
-- source:
--   Chemotaxis/Paper1/WaveLemma42Paper.lean, lines 1817-1828, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
open Chemotaxis

theorem Chemotaxis.Paper1.PaperLemma_4_2_paperWaveOperator_of_conditions_proof
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D)
    (u : ℝ → ℝ) (hu : InWaveTrapSet κ M u) :
    IsPaperFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) := by sorry
