-- Prove2me | Theorems.hex_81.hex_dc.Thm_Chemotaxis_Paper1_paperImplicitStep_ge_lowerBarrierPlateau_positive_tailfree
-- name    : Chemotaxis.Paper1.paperImplicitStep_ge_lowerBarrierPlateau_positive_tailfree
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:22:26.78267+00:00
-- url     : https://prove2.me/theorems/81dc3708-426d-5344-b486-b32e92d0ff4d
-- title:
--   Conditional lower plateau comparison for a chemotaxis Euler step
-- statement:
--   On the whole line, let $m\ge1$ be the chemotactic flux exponent, $\alpha\ge1$ the reaction exponent, $\gamma\ge1$ the signal production exponent, and $\chi$ the chemotactic sensitivity. Set $M=1$ if $\chi\le0$ and $M=(1-\chi)^{-1/\alpha}$ otherwise. Let $c$ be the wave speed and let $\kappa$ and $\widetilde\kappa$ be the barrier decay parameters. Assume $0<\kappa<1$, $\kappa<\widetilde\kappa\le\min\{(1+\alpha)\kappa,m\kappa+1/2,1\}$, $M\ge1$, $c=\kappa+\kappa^{-1}$, $0\le\chi<\min\{1/2,\chi_*\}$, $\chi<1/2$, and $\alpha=m+\gamma-1$. Here $\chi_*$ is the prescribed sensitivity cutoff for the system parameters.
--
--   Let the lower barrier parameter $D$ satisfy $D\ge1$ and $D>(1+|\chi|S)/Q$, where $S$ is the prescribed subsolution constant determined by $M,\kappa,\widetilde\kappa,m,\gamma$ and $Q$ is the prescribed speed denominator determined by $c,\widetilde\kappa$. Write $B$ for the raw lower profile and $x_+$ for its prescribed plateau junction, both determined by $\kappa,\widetilde\kappa,D$. The plateau barrier $L$ equals $B(x_+)$ for $x\le x_+$ and $B(x)$ for $x>x_+$. Assume $L(x)\le\min\{1,(1-2\chi)/(2(1-\chi)^2)\}$ for every $x\in\mathbb R$.
--
--   Let $u,Z,W$ be real-valued functions on $\mathbb R$. The frozen input $u$ is continuous and uniformly bounded and satisfies $0\le u(x)\le\min\{M,e^{-\kappa x}\}$ everywhere. Let $V$ be the whole-line Green potential of $u^\gamma$ for the elliptic operator $-\partial_x^2+1$. Define the wave operator with this frozen signal by $\mathcal L_u W=W''+cW'-\chi mW^{m-1}V'W'+W(1-\chi W^{m-1}V-W^\alpha+\chi W^{m+\gamma-1})$, where primes denote spatial derivatives. Let $\lambda>0$ be the reciprocal step size. Assume $W$ is twice continuously differentiable and that, for every $x\in\mathbb R$, $L(x)\le Z(x)$, $W(x)-\lambda^{-1}(\mathcal L_u W)(x)=Z(x)$, and $0\le W(x)\le M$. For a real constant $K\ge0$, assume $|W'(x)|\le K L(x)$ everywhere and
--   $$
--   \lambda^{-1}\bigl(R_{\alpha,M}+|\chi|M^\gamma P_{m,M}+|\chi|P_{m+\gamma,M}+|\chi|m^2M^{m+\gamma-1}K\bigr)<1.
--   $$
--   Here $R_{\alpha,M}$ is the reaction Lipschitz bound on $[0,M]$ and $P_{a,M}$ is the power Lipschitz bound for exponent $a$ on the same interval. Under these conditions, the comparison is
--   $$
--   L(x)\le W(x)\qquad\text{for every }x\in\mathbb R.
--   $$
--
--   This result transfers the lower plateau bound from the previous profile $Z$ to the implicit update $W$ under the stated derivative control and step-size restriction. No endpoint or asymptotic boundary condition on $W$ is imposed.
-- source:
--   Chemotaxis/Paper1/WavePositiveStepComparison.lean, lines 551-679, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
import Definitions.hex_68.hex_ff.Def_Chemotaxis_Paper1_WavePositivePlateauComparison
import Definitions.hex_31.hex_fe.Def_Chemotaxis_Paper1_WavePositiveStepComparison
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.paperImplicitStep_ge_lowerBarrierPlateau_positive_tailfree
    (p : CMParams) {c lam κ κtilde D K : ℝ} {u Z W : ℝ → ℝ}
    (hcond : PositivePaperLemma42ExactConditions
      p c κ κtilde (MChi p))
    (hD : paperDMin p.χ (MChi p) κ κtilde p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (hχhalf : p.χ < (1 / 2 : ℝ))
    (hplateau : ∀ x, lowerBarrierPlateau κ κtilde D x ≤
      paper1PositivePlateauFloor p)
    (hlam : 0 < lam)
    (hu : InWaveTrapSet κ (MChi p) u)
    (hprev : ∀ x, lowerBarrierPlateau κ κtilde D x ≤ Z x)
    (hstep : ∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x)
    (hW2 : ContDiff ℝ 2 W)
    (hWrange : ∀ x, W x ∈ Set.Icc (0 : ℝ) (MChi p))
    (hK : 0 ≤ K)
    (hWlog : ∀ x,
      |deriv W x| ≤ K * lowerBarrierPlateau κ κtilde D x)
    (hsmall : (1 / lam) *
      paperPositivePlateauStepCmono p (MChi p) K < 1) :
    ∀ x, lowerBarrierPlateau κ κtilde D x ≤ W x := by sorry
