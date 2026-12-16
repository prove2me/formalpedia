-- Prove2me | Theorems.hex_cb.hex_83.Thm_Chemotaxis_Paper1_weighted_resolver_gradient_of_ratio_bound
-- name    : Chemotaxis.Paper1.weighted_resolver_gradient_of_ratio_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:53.272885+00:00
-- url     : https://prove2.me/theorems/cb83ad52-c8f3-5a45-adf6-6e2cf89ba99c
-- title:
--   Conditional weighted squared-integral bound for the elliptic resolvent gradient
-- statement:
--   Let $k\in\mathbb R$ satisfy $0\le k<1$. Let $a\colon\mathbb R\to\mathbb R$ be continuous and strictly positive at every point. Assume that for every $x,y\in\mathbb R$, $a(x)\le e^{k|x-y|}a(y)$. Let $s\colon\mathbb R\to\mathbb R$ be a continuous bounded source and assume that $y\mapsto(a(y)s(y))^2$ is Lebesgue integrable. Define the whole-line elliptic resolvent with unit decay and unit source coefficient by $v(x)=\tfrac12\int_{\mathbb R}e^{-|x-y|}s(y)\,dy$, where $x$ is the observation point and $y$ is the source variable. Write $v'$ for the ordinary spatial derivative. Under these conditions the following conclusions hold.
--
--   1. The function $x\mapsto(a(x)v'(x))^2$ is Lebesgue integrable.
--   2. Its integral satisfies
--
--   $$
--   \int_{\mathbb R}(a(x)v'(x))^2\,dx
--   \le
--   \frac{1}{(1-k)^2}\int_{\mathbb R}(a(y)s(y))^2\,dy.
--   $$
--
--   The estimate transfers squared-integral control from the weighted source to the resolvent gradient multiplied by the same weight. The derivative acts on the resolvent, not on the weight.
-- source:
--   Chemotaxis/Paper1/Theorem12WeightedResolverEta.lean, lines 68-233, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem Chemotaxis.Paper1.weighted_resolver_gradient_of_ratio_bound
    {a s : ℝ → ℝ} {k : ℝ}
    (hk0 : 0 ≤ k) (hk1 : k < 1)
    (ha : Continuous a) (ha_pos : ∀ x, 0 < a x)
    (hratio : ∀ x y, a x ≤ Real.exp (k * |x - y|) * a y)
    (hs : IsCUnifBdd s)
    (hsource : Integrable (fun y => (a y * s y) ^ 2)) :
    Integrable (fun x => (a x * deriv (Psi s 1 1) x) ^ 2) ∧
      (∫ x : ℝ, (a x * deriv (Psi s 1 1) x) ^ 2) ≤
        (1 / (1 - k)) ^ 2 * ∫ y : ℝ, (a y * s y) ^ 2 := by sorry
