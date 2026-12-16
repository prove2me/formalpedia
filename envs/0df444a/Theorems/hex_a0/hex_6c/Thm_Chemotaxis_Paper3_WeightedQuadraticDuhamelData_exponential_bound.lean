-- Prove2me | Theorems.hex_a0.hex_6c.Thm_Chemotaxis_Paper3_WeightedQuadraticDuhamelData_exponential_bound
-- name    : Chemotaxis.Paper3.WeightedQuadraticDuhamelData.exponential_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:01:34.881521+00:00
-- url     : https://prove2.me/theorems/a06cf2c9-c29e-5db7-9bf4-ab3e97226105
-- title:
--   Conditional exponential decay under a quadratic Duhamel estimate
-- statement:
--   This conditional result concerns a real-valued size function $y$ that is nonnegative and continuous on $[0,\infty)$. Let $0<\theta<1$ be the singularity exponent, let $\sigma$ be the smoothing decay rate, let $d$ be the linear decay rate, and let $\lambda$ be the target decay rate with $0<\lambda<\sigma$ and $\lambda\le d$. Let $A,B\ge0$ be the linear and quadratic estimate constants, and let $D\ge0$ be the size of the initial datum. Let $R>0$ be the target radius and $P>0$ the radius within which the quadratic estimate is valid, with $R\le P$.
--
--   For every $t\ge0$, assume the function $s\mapsto(t-s)^{-\theta}e^{-\sigma(t-s)}y(s)^2$ is Lebesgue integrable on the interval from $0$ to $t$, where $s$ is the integration time. Assume $y(0)\le AD$. For every $t\ge0$ such that $y(s)\le P$ for all $s\in[0,t]$, assume
--
--   $$
--   y(t)\le Ae^{-dt}D+B\int_0^t(t-s)^{-\theta}e^{-\sigma(t-s)}y(s)^2\,ds.
--   $$
--
--   Require $AD\le R/2$ and $BR^2K(\theta,\sigma-\lambda)\le R/4$, where $K$ is the singular kernel mass factor used in the quadratic smallness condition. Its defining expression is not supplied. Then
--
--   $$
--   y(t)\le Re^{-\lambda t}\qquad\text{for every }t\ge0.
--   $$
--
--   The result yields a global exponential estimate even though the quadratic Duhamel inequality is assumed only on time intervals where the size stays within the radius of validity.
-- source:
--   Chemotaxis/Paper3/WeightedDuhamelStability.lean, lines 57-290, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d6.hex_0c.Def_Chemotaxis_Paper3_WeightedDuhamelStability
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis
open Chemotaxis.Paper3
open MeasureTheory Set Real

theorem Chemotaxis.Paper3.WeightedQuadraticDuhamelData.exponential_bound
    {size : ℝ → ℝ} (H : WeightedQuadraticDuhamelData size) :
    ∀ t, 0 ≤ t → size t ≤ H.radius * Real.exp (-H.rate * t) := by sorry
