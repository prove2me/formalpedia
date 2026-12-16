-- Prove2me | Theorems.hex_d1.hex_62.Thm_Chemotaxis_Paper1_weighted_resolver_value_of_ratio_bound
-- name    : Chemotaxis.Paper1.weighted_resolver_value_of_ratio_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:54.781098+00:00
-- url     : https://prove2.me/theorems/d162f05a-b4ee-5768-937f-16942e7d2d02
-- title:
--   Conditional weighted squared-integral bound for the elliptic resolvent value
-- statement:
--   Let $k\in\mathbb R$ satisfy $k<1$. Let $a\colon\mathbb R\to\mathbb R$ be continuous and strictly positive at every point. Assume that for every $x,y\in\mathbb R$, $a(x)\le e^{k|x-y|}a(y)$. Let $s\colon\mathbb R\to\mathbb R$ be a continuous bounded source and assume that $y\mapsto(a(y)s(y))^2$ is Lebesgue integrable. The whole-line elliptic resolvent with unit decay and unit source coefficient is $v(x)=\tfrac12\int_{\mathbb R}e^{-|x-y|}s(y)\,dy$, where $x$ is the observation point and $y$ is the source variable. Under these conditions the following conclusions hold.
--
--   1. The function $x\mapsto(a(x)v(x))^2$ is Lebesgue integrable.
--   2. Its integral satisfies
--
--   $$
--   \int_{\mathbb R}(a(x)v(x))^2\,dx
--   \le
--   \frac{1}{(1-k)^2}\int_{\mathbb R}(a(y)s(y))^2\,dy.
--   $$
--
--   The estimate transfers squared-integral control from the weighted source to the resolvent value multiplied by the same weight.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityCapResolverValue.lean, lines 21-163, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem Chemotaxis.Paper1.weighted_resolver_value_of_ratio_bound
    {a s : ℝ → ℝ} {k : ℝ}
    (hk1 : k < 1)
    (ha : Continuous a) (ha_pos : ∀ x, 0 < a x)
    (hratio : ∀ x y, a x ≤ Real.exp (k * |x - y|) * a y)
    (hs : IsCUnifBdd s)
    (hsource : Integrable (fun y => (a y * s y) ^ 2)) :
    Integrable (fun x => (a x * Psi s 1 1 x) ^ 2) ∧
      (∫ x : ℝ, (a x * Psi s 1 1 x) ^ 2) ≤
        (1 / (1 - k)) ^ 2 * ∫ y : ℝ, (a y * s y) ^ 2 := by sorry
