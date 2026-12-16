-- Prove2me | Theorems.hex_5e.hex_e1.Thm_Chemotaxis_Paper1_paperGreenSingleOrbitClosedGraph_of_stepAnalytic
-- name    : Chemotaxis.Paper1.paperGreenSingleOrbitClosedGraph_of_stepAnalytic
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:09:20.191112+00:00
-- url     : https://prove2.me/theorems/5ee1563f-6778-5533-aa71-2c147b75fb5a
-- title:
--   Conditional closed-graph result for a single Green orbit
-- statement:
--   All profiles are real-valued functions on $\mathbb R$. Let $p=(m,\alpha,\gamma,\chi)$ be the chemotaxis parameter tuple, with diffusion exponent $m\ge1$, model exponents $\alpha,\gamma\ge1$, and chemotactic sensitivity $\chi\in\mathbb R$. Let $c\in\mathbb R$ be the wave speed, $\lambda>0$ the resolvent parameter, $M>0$ the barrier height parameter, $\kappa\in\mathbb R$ the barrier weight parameter, and $\Lambda\ge0$ the common step bound parameter. Write $A_{\kappa,M}$ for the upper wave barrier, $K$ for the whole-line Green kernel at $c$ and $\lambda$, $r_\pm=(-c\pm\sqrt{c^2+4\lambda})/2$ for its characteristic roots, and $\delta=r_+-r_-$ for their separation. Assume that the frozen profile $u$ and the limit profile $W$ are continuous, uniformly bounded, and nonincreasing. Each of these profiles $v$ satisfies $0\le v(x)\le A_{\kappa,M}(x)$ for every $x\in\mathbb R$.
--
--   Let $(z_k)_{k\in\mathbb N}$ be a sequence of profiles. For each $k$, assume that the source $S_k$ for the step with frozen profile $u$, old profile $z_k$, and new profile $z_{k+1}$ is the source prescribed by the chemotaxis step at $p,c,\lambda$. Assume that $S_k$ is continuous and that $z_{k+1}$ is its Green convolution, given at every $x$ by $\int_{\mathbb R}K(x-y)S_k(y)\,dy$. Assume there is a real bound $B_k$ with $|S_k(y)|\le B_k$ for every $y\in\mathbb R$ and $\Lambda=2B_k/\delta$. For each $x\in\mathbb R$, assume that $e^{-r_+y}S_k(y)$ is integrable in $y$ on $(x,\infty)$, that $e^{-r_-y}S_k(y)$ is integrable in $y$ on $(-\infty,x]$, and that the translated integrand $K(-t)S_k(x+t)$ is integrable in $t$ on $\mathbb R$. Also assume $0\le z_{k+1}(x)\le M$ for every $k$ and $x$.
--
--   Let $(k_n)_{n\in\mathbb N}$ be a sequence of natural-number indices tending to infinity, so every natural-number threshold is eventually met or exceeded. Assume that both $z_{k_n}$ and $z_{k_n+1}$ converge locally uniformly to $W$. More precisely, for every radius $a>0$ and tolerance $\varepsilon>0$ there is a natural-number threshold $N$ such that for all $n\ge N$ and all $x\in[-a,a]$, both $|z_{k_n}(x)-W(x)|$ and $|z_{k_n+1}(x)-W(x)|$ are less than $\varepsilon$. Assume also that $u=W$.
--
--   Under these conditions the following conclusions hold.
--
--   1. The limit is fixed pointwise by the implicit Euler step operator $\mathcal I_{p,c,h}$ with step size $h=1/\lambda$. This operator subtracts $h$ times the traveling-wave differential operator evaluated at the frozen and new profiles from the new profile itself.
--   $$
--   \mathcal I_{p,c,1/\lambda}(u,W)(x)=W(x)\qquad\text{for every }x\in\mathbb R.
--   $$
--   2. The profile $W$ is differentiable at every point of $\mathbb R$.
--   3. Its derivative $W'$ is differentiable at every point of $\mathbb R$.
--   4. There exist a continuous source $S$ on $\mathbb R$ and real numbers $B,L$ such that $|S(y)|\le B$ for every $y\in\mathbb R$, $S(y)\to L$ as $y\to-\infty$, and
--   $$
--   W(x)=\int_{\mathbb R}K(x-y)S(y)\,dy\qquad\text{for every }x\in\mathbb R.
--   $$
--   Here $B$ is a bound for the representing source and $L$ is its finite left-tail limit.
--
--   This result identifies a common locally uniform limit of consecutive orbit profiles as an implicit-step fixed point when it coincides with the frozen profile. It also gives twice differentiability and a whole-line Green representation whose source has a finite left-tail limit.
-- source:
--   Chemotaxis/Paper1/WavePaperSingleOrbitClosedGraph.lean, lines 11-197, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_07.hex_c7.Def_Chemotaxis_Paper1_WavePaperRotheCompactness
import Definitions.hex_51.hex_00.Def_Chemotaxis_Paper1_WavePaperRotheConstruction
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Set Topology
open Chemotaxis

theorem Chemotaxis.Paper1.paperGreenSingleOrbitClosedGraph_of_stepAnalytic
    (p : CMParams) (c lam M κ Λ : ℝ)
    (hM : 0 < M) (hΛ : 0 ≤ Λ) (hlam : 0 < lam)
    (u : ℝ → ℝ) (hu : InMonotoneWaveTrapSet κ M u)
    (z : ℕ → ℝ → ℝ)
    (hanalytic : ∀ k,
      PaperStepAnalytic p c lam M κ Λ u (z k) (z (k + 1)))
    (hnew0 : ∀ k x, 0 ≤ z (k + 1) x)
    (hnewM : ∀ k x, z (k + 1) x ≤ M)
    (W : ℝ → ℝ) (hW : InMonotoneWaveTrapSet κ M W)
    (ks : ℕ → ℕ) (_hks : Tendsto ks atTop atTop)
    (hold : LocallyUniformConverges (fun n => z (ks n)) W)
    (hnew : LocallyUniformConverges (fun n => z (ks n + 1)) W)
    (hdiag : u = W) :
    (∀ x, paperImplicitStepOp p c (1 / lam) u W x = W x) ∧
      Differentiable ℝ W ∧ Differentiable ℝ (deriv W) ∧
      PaperGreenSourceTailData c lam W := by sorry
