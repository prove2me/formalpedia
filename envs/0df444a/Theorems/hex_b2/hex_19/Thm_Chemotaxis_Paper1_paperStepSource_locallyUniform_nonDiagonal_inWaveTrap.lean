-- Prove2me | Theorems.hex_b2.hex_19.Thm_Chemotaxis_Paper1_paperStepSource_locallyUniform_nonDiagonal_inWaveTrap
-- name    : Chemotaxis.Paper1.paperStepSource_locallyUniform_nonDiagonal_inWaveTrap
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:15:57.719939+00:00
-- url     : https://prove2.me/theorems/b21911b0-25c2-54c2-acf9-f26a0fdf6ed2
-- title:
--   Conditional local uniform convergence of implicit Euler Green sources
-- statement:
--   Let $p=(m,\alpha,\gamma,\chi)$ be the real parameter tuple of the parabolic–elliptic chemotaxis system, with $m,\alpha,\gamma\ge 1$ and sensitivity $\chi$. Let $c$, $\lambda$, and $\kappa$ be real, and let $M>0$. The parameter $c$ is the wave speed and does not enter the source explicitly. The parameter $\lambda$ weights the auxiliary profile. Let $(u_n)$, $(Z_n)$, and $(W_n)$ be sequences of real-valued profiles on $\mathbb R$, indexed by $n\in\mathbb N$, with respective limits $u$, $Z$, and $W$. Assume that every $u_n$ and $u$ is continuous and uniformly bounded on $\mathbb R$, with values between zero and $\min\{M,e^{-\kappa x}\}$ at every $x\in\mathbb R$. Assume also that $0\le W_n(x)\le M$ for every $n$ and $x$, and that $0\le W(x)\le M$ for every $x$.
--
--   Assume that $u_n\to u$, $Z_n\to Z$, $W_n\to W$, and $W_n'\to W'$ locally uniformly, where primes denote spatial derivatives. Each such convergence means that for every $R>0$ and every $\varepsilon>0$, all sufficiently large $n$ have absolute error less than $\varepsilon$ at every $x\in[-R,R]$. Assume separately that for every $R>0$ there is a $B\ge 0$ such that $|W'(x)|\le B$ for every $x\in[-R,R]$. Write $\mathcal N_p(v,w)$ for the nonlinear part of the implicit Euler source with frozen profile $v$ and trial profile $w$. Under these assumptions the Green sources converge locally uniformly in the same sense.
--
--   $$
--   \mathcal N_p(u_n,W_n)+\lambda Z_n \longrightarrow \mathcal N_p(u,W)+\lambda Z.
--   $$
--
--   This conditional result supplies sequential continuity of the Green source on the stated class of convergent triples. The frozen, auxiliary, and trial profiles need not coincide.
-- source:
--   Chemotaxis/Paper1/WavePositiveFrozenEllipticDep.lean, lines 273-423, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_84.hex_d4.Def_Chemotaxis_Paper1_WavePaperTermConvergence
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open Chemotaxis

theorem Chemotaxis.Paper1.paperStepSource_locallyUniform_nonDiagonal_inWaveTrap
    (p : CMParams) {c lam M κ : ℝ}
    {us Zs Ws : ℕ → ℝ → ℝ} {u Z W : ℝ → ℝ}
    (hM : 0 < M)
    (husTrap : ∀ n, InWaveTrapSet κ M (us n))
    (huTrap : InWaveTrapSet κ M u)
    (hWs0 : ∀ n x, 0 ≤ Ws n x) (hWsM : ∀ n x, Ws n x ≤ M)
    (hW0 : ∀ x, 0 ≤ W x) (hWM : ∀ x, W x ≤ M)
    (hus : LocallyUniformConverges us u)
    (hZs : LocallyUniformConverges Zs Z)
    (hWs : LocallyUniformConverges Ws W)
    (hWds : LocallyUniformConverges
      (fun n x => deriv (Ws n) x) (fun x => deriv W x))
    (hbddDerivW : LocallyBoundedOnCompacts (fun x => deriv W x)) :
    LocallyUniformConverges
      (fun n => paperStepSource p c lam (us n) (Zs n) (Ws n))
      (paperStepSource p c lam u Z W) := by sorry
