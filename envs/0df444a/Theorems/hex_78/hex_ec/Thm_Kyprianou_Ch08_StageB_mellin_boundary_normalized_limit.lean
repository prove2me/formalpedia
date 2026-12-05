-- Prove2me | Theorems.hex_78.hex_ec.Thm_Kyprianou_Ch08_StageB_mellin_boundary_normalized_limit
-- name    : Kyprianou.Ch08.StageB.mellin_boundary_normalized_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:27:46.914603+00:00
-- url     : https://prove2.me/theorems/78ecacfa-cecb-5c51-85a5-312d05c0d4c4
-- title:
--   Normalized positive Mellin integral tends to one
-- statement:
--   Let G be a measurable weight nonnegative on (0,infinity), tending to one from the right at zero. If its Mellin integral is finite at one positive exponent nu0, the integral is finite for all sufficiently small positive nu and nu times the integral converges to one as nu tends to zero from the right.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.mellin_boundary_normalized_limit (G : ℝ → ℝ) (hG : Measurable G)
    (hGn : ∀ u : ℝ, 0 < u → 0 ≤ G u)
    (hG₀ : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 1))
    (ν₀ : ℝ) (hν₀ : 0 < ν₀)
    (hI : IntegrableOn (fun u : ℝ => G u * u ^ (ν₀ - 1)) (Ioi 0)) :
    (∀ᶠ ν : ℝ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun u : ℝ => G u * u ^ (ν - 1)) (Ioi 0)) ∧
    Tendsto (fun ν : ℝ => ν * (∫ u in Ioi (0 : ℝ), G u * u ^ (ν - 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by sorry
