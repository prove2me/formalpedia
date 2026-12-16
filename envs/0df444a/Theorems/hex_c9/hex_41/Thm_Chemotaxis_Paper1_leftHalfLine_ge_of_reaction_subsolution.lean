-- Prove2me | Theorems.hex_c9.hex_41.Thm_Chemotaxis_Paper1_leftHalfLine_ge_of_reaction_subsolution
-- name    : Chemotaxis.Paper1.leftHalfLine_ge_of_reaction_subsolution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:01:35.831626+00:00
-- url     : https://prove2.me/theorems/c941e9dc-06e6-5895-b422-6a0d614dc182
-- title:
--   Lower comparison with a scalar reaction subsolution on a left half-line
-- statement:
--   Let $\alpha\ge 1$ be a real reaction exponent and write $g(s)=s(1-s^\alpha)$ for the logistic reaction at density $s\ge 0$. Let $T>0$ be the final time, $z_0\in\mathbb R$ the spatial endpoint, $c\in\mathbb R$ the drift coefficient and $M\ge 0$ the common upper bound. Let $q\colon\mathbb R^2\to\mathbb R$ be a jointly continuous density and let $b\colon\mathbb R\to\mathbb R$ be a continuous scalar lower comparison profile. For every $t\in[0,T]$, assume $q(t,x)\in[0,M]$ for every $x\le z_0$ and $b(t)\in[0,M]$. Assume $b(0)\le q(0,x)$ for every $x\le z_0$ and $b(t)\le q(t,z_0)$ for every $t\in[0,T]$.
--
--   For every $t\in(0,T]$ and every $x\in\mathbb R$, assume that the time derivative $q_t$ and the first and second spatial derivatives $q_x$ and $q_{xx}$ exist at $(t,x)$. Assume that the time derivative $b'(t)$ exists for every $t\in(0,T]$. The differential inequalities are
--   $$
--   q_t(t,x)\ge q_{xx}(t,x)+c q_x(t,x)+g(q(t,x))\qquad\text{for every }t\in(0,T]\text{ and every }x<z_0,
--   $$
--   $$
--   b'(t)\le g(b(t))\qquad\text{for every }t\in(0,T].
--   $$
--   Then
--   $$
--   b(t)\le q(t,x)\qquad\text{for every }t\in[0,T]\text{ and every }x\le z_0.
--   $$
--
--   The comparison propagates the initial and endpoint ordering between a scalar reaction subsolution and a parabolic supersolution throughout the closed left half-line.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityChiZeroHalfLineComparisonNatural.lean, lines 18-217, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

open Filter Topology Set Real
open Chemotaxis
open Chemotaxis.Paper1

theorem Chemotaxis.Paper1.leftHalfLine_ge_of_reaction_subsolution
    {alpha T z₀ c M : ℝ} {q : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (halpha : 1 ≤ alpha) (hT : 0 < T) (hM : 0 ≤ M)
    (hcontq : Continuous (fun p : ℝ × ℝ => q p.1 p.2))
    (hcontb : Continuous b)
    (hqrange : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic z₀,
      q t x ∈ Set.Icc (0 : ℝ) M)
    (hbrange : ∀ t ∈ Set.Icc (0 : ℝ) T, b t ∈ Set.Icc (0 : ℝ) M)
    (hinit : ∀ x ∈ Set.Iic z₀, b 0 ≤ q 0 x)
    (hboundary : ∀ t ∈ Set.Icc (0 : ℝ) T, b t ≤ q t z₀)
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
    (hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T → x < z₀ →
      deriv (fun s : ℝ => q s x) t ≥
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x +
          c * deriv (fun y : ℝ => q t y) x + reactionFun alpha (q t x))
    (hpdeb : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv b t ≤ reactionFun alpha (b t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Iic z₀, b t ≤ q t x := by sorry
