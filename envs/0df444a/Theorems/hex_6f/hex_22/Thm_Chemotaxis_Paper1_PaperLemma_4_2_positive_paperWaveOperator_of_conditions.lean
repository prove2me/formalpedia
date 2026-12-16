-- Prove2me | Theorems.hex_6f.hex_22.Thm_Chemotaxis_Paper1_PaperLemma_4_2_positive_paperWaveOperator_of_conditions
-- name    : Chemotaxis.Paper1.PaperLemma_4_2_positive_paperWaveOperator_of_conditions
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:22:31.186696+00:00
-- url     : https://prove2.me/theorems/6f225476-308f-585b-bb5d-4352e2a8a78f
-- title:
--   Conditional lower-barrier inequality for a frozen chemotaxis wave with nonnegative sensitivity
-- statement:
--   Let $m$, $\alpha$, and $\gamma$ be real exponents for chemotactic mobility, reaction, and signal production, respectively, with $m\ge 1$, $\alpha\ge 1$, and $\gamma\ge 1$. Write $\chi_*$ for the sensitivity threshold associated with the system parameters $(m,\alpha,\gamma,\chi)$, where $\chi$ is the chemotactic sensitivity. The result is conditional on the corrected sensitivity restriction $0\le\chi<\min\{1/2,\chi_*\}$, which includes zero sensitivity, and on the exponent relation $\alpha=m+\gamma-1$.
--
--   Let $\kappa$ and $\widetilde\kappa$ be real decay rates satisfying $0<\kappa<1$ and $\kappa<\widetilde\kappa\le\min\{(1+\alpha)\kappa,\min\{m\kappa+1/2,1\}\}$. Let $c=\kappa+\kappa^{-1}$ be the wave speed, and let $M\ge 1$ be a real upper bound for the input profile. Define the threshold for the real barrier coefficient $D$ by
--   $$
--   D_{\min}=\frac{1+|\chi|K}{c\widetilde\kappa-\widetilde\kappa^2-1},\qquad
--   K=\bigl(m(\widetilde\kappa+\kappa)+1\bigr)
--   \begin{cases}
--   M^\gamma+\dfrac34 & \text{if }\gamma\kappa=1,\\
--   \dfrac{1}{1-\gamma^2\kappa^2} & \text{if }\gamma\kappa<1,\\
--   \dfrac{M^\gamma(\kappa^2\gamma^2-1)+\gamma\kappa}{\kappa^2\gamma^2-1} & \text{if }\gamma\kappa>1.
--   \end{cases}
--   $$
--   For any $D>D_{\min}$ with $D\ge 1$, define the lower barrier $W(x)=e^{-\kappa x}-D e^{-\widetilde\kappa x}$ for $x\in\mathbb R$ and the left endpoint $x_-=\log D/(\widetilde\kappa-\kappa)$, where $\log$ is the natural logarithm. For every bounded continuous profile $u$ on $\mathbb R$ satisfying $0\le u(x)\le\min\{M,e^{-\kappa x}\}$ for every $x\in\mathbb R$, let its frozen signal be $V(x)=\tfrac12\int_{\mathbb R}e^{-|x-y|}u(y)^\gamma\,dy$, where $y$ is the integration variable. Then, with primes denoting derivatives in the traveling coordinate $x$, the pointwise inequality is
--   $$
--   W''+cW'-\chi m W^{m-1}V'W'+W\bigl(1-\chi W^{m-1}V\bigr)-\bigl(W^\alpha-\chi W^{m+\gamma-1}\bigr)\ge 0
--   \qquad\text{for every }x\in(x_-,\infty).
--   $$
--   All terms are evaluated at $x$. The inequality is asserted only on the open half-line and does not impose a boundary condition at $x_-$.
--
--   The inequality certifies the exponential difference as a subsolution of the traveling-wave operator on that half-line, with the signal held fixed by the independently chosen input profile $u$.
--
--   See also Shen (arXiv 2605.04401v1), Lemma 4.2, PDF p. 27.
-- source:
--   Chemotaxis/Paper1/WaveLemma42Paper.lean, lines 2594-2606, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
open Chemotaxis

theorem Chemotaxis.Paper1.PaperLemma_4_2_positive_paperWaveOperator_of_conditions
    {p : CMParams} {c κ κtilde M D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hD_ge_one : 1 ≤ D)
    (u : ℝ → ℝ) (hu : InWaveTrapSet κ M u) :
    IsPaperFrozenSubSolutionOn p c u (lowerBarrierRaw κ κtilde D)
      (Set.Ioi (lowerBarrierXMinus κ κtilde D)) := by sorry
