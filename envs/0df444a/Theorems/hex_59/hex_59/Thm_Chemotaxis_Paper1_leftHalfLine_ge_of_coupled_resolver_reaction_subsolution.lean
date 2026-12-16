-- Prove2me | Theorems.hex_59.hex_59.Thm_Chemotaxis_Paper1_leftHalfLine_ge_of_coupled_resolver_reaction_subsolution
-- name    : Chemotaxis.Paper1.leftHalfLine_ge_of_coupled_resolver_reaction_subsolution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:07.532321+00:00
-- url     : https://prove2.me/theorems/5959db11-f31c-5bfe-93b9-57d982e9f358
-- title:
--   Conditional lower comparison on a left half-line for a coupled chemotaxis equation
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for chemotactic sensitivity, logistic reaction and signal production, respectively, and let $\chi>0$ be the chemotactic coefficient. Let $T>0$ be the final time, $x_0\in\mathbb R$ the spatial endpoint and $c\in\mathbb R$ the drift coefficient. Let $0\le M\le G$ be density bounds and let $D_+\in\mathbb R$ be a proposed upper bound on the signal. Let $q\colon\mathbb R^2\to\mathbb R$ be a jointly continuous density and let $b\colon\mathbb R\to\mathbb R$ be a continuous scalar lower comparison profile. For every $t\in[0,T]$, assume $0\le q(t,x)\le G$ for all $x\in\mathbb R$, $0\le q(t,x)\le M$ for all $x\le x_0$, and $0\le b(t)\le M$. Assume $b(0)\le q(0,x)$ for every $x\le x_0$ and $b(t)\le q(t,x_0)$ for every $t\in[0,T]$.
--
--   For every $t\in(0,T]$ and every $x\in\mathbb R$, assume that the time derivative $q_t$ and the first and second spatial derivatives $q_x$ and $q_{xx}$ exist at $(t,x)$. Assume that the time derivative $b'(t)$ exists for every $t\in(0,T]$. For each $t\in[0,T]$, let $v(t,\cdot)$ be the bounded whole-line solution of $-v_{xx}+v=q(t,\cdot)^\gamma$. Write $v_x$ for its spatial derivative and $g(s)=s(1-s^\alpha)$ for the reaction at density $s\ge 0$. For every $t\in(0,T]$ and every $x<x_0$, assume
--   $$
--   q_t=q_{xx}+c q_x-\chi\bigl(mq^{m-1}q_xv_x+q^m(v-q^\gamma)\bigr)+g(q),
--   $$
--   with the terms evaluated at $(t,x)$.
--
--   The lower comparison is conditional on the additional bound $v(t,x)\le D_+$ for every $t\in(0,T]$ and every $x<x_0$. Assume also that the scalar profile satisfies
--   $$
--   b'(t)+\chi b(t)^m\bigl(D_+-b(t)^\gamma\bigr)\le g(b(t))\qquad\text{for every }t\in(0,T].
--   $$
--   Then
--   $$
--   b(t)\le q(t,x)\qquad\text{for every }t\in[0,T]\text{ and every }x\le x_0.
--   $$
--
--   The comparison propagates the initial and endpoint ordering to the entire left half-line using a scalar lower profile whose reaction inequality incorporates the upper bound on the elliptic signal.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosHalfLineWeightedComparison.lean, lines 159-488, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.leftHalfLine_ge_of_coupled_resolver_reaction_subsolution
    (p : CMParams) (hchi_pos : 0 < p.χ)
    {T x₀ c M G Dup : ℝ} {q : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hMG : M ≤ G)
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hcontb : Continuous b)
    (hqglobal : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      q t x ∈ Set.Icc (0 : ℝ) G)
    (hqleft : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀,
      q t x ∈ Set.Icc (0 : ℝ) M)
    (hbrange : ∀ t ∈ Set.Icc (0 : ℝ) T,
      b t ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic x₀, b 0 ≤ q 0 x)
    (hboundary : ∀ t ∈ Set.Icc (0 : ℝ) T, b t ≤ q t x₀)
    (htimeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun s : ℝ => q s x)
        (deriv (fun s : ℝ => q s x) t) t)
    (hspace1q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => q t y)
        (deriv (fun y : ℝ => q t y) x) x)
    (hspace2q : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt (fun y : ℝ => deriv (fun z : ℝ => q t z) y)
        (deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x) x)
    (htimeb : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      HasDerivAt b (deriv b t) t)
    (hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      deriv (fun s : ℝ => q s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x +
          c * deriv (fun y : ℝ => q t y) x -
          p.χ *
            (p.m * (q t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => q t y) x *
                deriv (frozenElliptic p (q t)) x +
              (q t x) ^ p.m *
                (frozenElliptic p (q t) x - (q t x) ^ p.γ)) +
          reactionFun p.α (q t x))
    (hresolver : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < x₀ →
      frozenElliptic p (q t) x ≤ Dup)
    (hpdeb : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv b t + p.χ * (b t) ^ p.m * (Dup - (b t) ^ p.γ) ≤
        reactionFun p.α (b t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic x₀, b t ≤ q t x := by sorry
