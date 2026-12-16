-- Prove2me | Theorems.hex_4e.hex_ca.Thm_Chemotaxis_Paper1_wholeLine_ge_of_coupled_resolver_reaction_subsolution
-- name    : Chemotaxis.Paper1.wholeLine_ge_of_coupled_resolver_reaction_subsolution
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:37:06.942523+00:00
-- url     : https://prove2.me/theorems/4eca6e09-43e6-599b-86ca-299658988cb5
-- title:
--   Conditional lower comparison from an upper elliptic resolvent bound
-- statement:
--   Let $m,\alpha,\gamma\ge 1$ be real exponents for the chemotactic flux, logistic reaction, and elliptic source, respectively, and let $\chi>0$ be the chemotactic sensitivity. Let $T>0$ be the time horizon, $G\ge 0$ the common range bound, and $D_+\in\mathbb R$ an upper bound for the elliptic resolvent. Let $q(t,x)$ be a jointly continuous real-valued population on $\mathbb R^2$, with $t$ denoting time and $x$ position. Let $b$ be a continuous real-valued function on $\mathbb R$ serving as a spatially constant lower comparison function. For every $t\in[0,T]$, assume $b(t)\in[0,G]$ and $q(t,x)\in[0,G]$ for every $x\in\mathbb R$. Assume $b(0)\le q(0,x)$ for every $x\in\mathbb R$. There are no spatial boundary conditions.
--
--   For every $t\in(0,T]$ and every $x\in\mathbb R$, assume the ordinary time derivative $q_t$ and the first and second spatial derivatives $q_x$ and $q_{xx}$ exist and satisfy
--   $$
--   q_t=q_{xx}-\chi\bigl(m q^{m-1}q_xv_x+q^m(v-q^\gamma)\bigr)+q(1-q^\alpha).
--   $$
--   Here $v(t,\cdot)$ is the bounded whole-line elliptic resolvent satisfying $v-v_{xx}=q^\gamma$, and $v_x$ is its spatial derivative. Assume $v(t,x)\le D_+$ for every $t\in(0,T]$ and every $x\in\mathbb R$. For every $t\in(0,T]$, assume the ordinary derivative $b'(t)$ exists and satisfies
--   $$
--   b'(t)+\chi b(t)^m\bigl(D_+-b(t)^\gamma\bigr)\le b(t)\bigl(1-b(t)^\alpha\bigr).
--   $$
--   The conditional conclusion is
--   $$
--   b(t)\le q(t,x)\qquad \text{for every }t\in[0,T]\text{ and every }x\in\mathbb R.
--   $$
--
--   The result uses an upper bound on the coupled elliptic field to turn a scalar differential subsolution into a pointwise lower bound for the population.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosWholeLineComparisonNatural.lean, lines 159-465, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter Topology Set Real
open Chemotaxis

theorem Chemotaxis.Paper1.wholeLine_ge_of_coupled_resolver_reaction_subsolution
    (p : CMParams) (hchi_pos : 0 < p.χ)
    {T G Dup : ℝ} {q : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    (hT : 0 < T) (hG : 0 ≤ G)
    (hcontq : Continuous (fun z : ℝ × ℝ => q z.1 z.2))
    (hcontb : Continuous b)
    (hqrange : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
      q t x ∈ Set.Icc (0 : ℝ) G)
    (hbrange : ∀ t ∈ Set.Icc (0 : ℝ) T,
      b t ∈ Set.Icc (0 : ℝ) G)
    (hinit : ∀ x, b 0 ≤ q 0 x)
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
    (hpdeq : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv (fun s : ℝ => q s x) t =
        deriv (fun y : ℝ => deriv (fun z : ℝ => q t z) y) x -
          p.χ *
            (p.m * (q t x) ^ (p.m - 1) *
                deriv (fun y : ℝ => q t y) x *
                deriv (frozenElliptic p (q t)) x +
              (q t x) ^ p.m *
                (frozenElliptic p (q t) x - (q t x) ^ p.γ)) +
          reactionFun p.α (q t x))
    (hresolver : ∀ ⦃t x : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      frozenElliptic p (q t) x ≤ Dup)
    (hpdeb : ∀ ⦃t : ℝ⦄, t ∈ Set.Ioc (0 : ℝ) T →
      deriv b t + p.χ * (b t) ^ p.m * (Dup - (b t) ^ p.γ) ≤
        reactionFun p.α (b t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, b t ≤ q t x := by sorry
