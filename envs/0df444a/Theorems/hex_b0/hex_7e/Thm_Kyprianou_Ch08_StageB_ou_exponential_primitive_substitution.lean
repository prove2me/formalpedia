-- Prove2me | Theorems.hex_b0.hex_7e.Thm_Kyprianou_Ch08_StageB_ou_exponential_primitive_substitution
-- name    : Kyprianou.Ch08.StageB.ou_exponential_primitive_substitution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:17:06.987491+00:00
-- url     : https://prove2.me/theorems/b07eb5ba-e782-53dc-90c7-23c6f3fd44c0
-- title:
--   Exponential substitution in the OU Laplace exponent integral
-- statement:
--   The time integral of ψ(v·exp(−r(t−s))) equals the OU Laplace primitive A(v)−A(v·exp(−rt)), for r,v>0 and the locally integrable quotient ψ(u)/u.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.ou_exponential_primitive_substitution (ψ : ℝ → ℝ) (r v t : ℝ) (hr : 0 < r) (hv : 0 < v)
    (hψ : ContinuousOn ψ (Ioi 0))
    (hLoc : ∀ b : ℝ, 0 < b → IntervalIntegrable (fun u => ψ u/u) volume 0 b) :
    let c := Real.exp (-r*t)
    let A := fun z : ℝ => (1/r) * (∫ u in (0:ℝ)..z, ψ u/u)
    (∫ u in (0:ℝ)..t, ψ (v * Real.exp (-r*(t-u)))) = A v - A (c*v) := by sorry
