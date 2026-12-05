-- Prove2me | Theorems.hex_76.hex_a7.Thm_Kyprianou_Ch08_StageB_mellin_boundary_split_bounds
-- name    : Kyprianou.Ch08.StageB.mellin_boundary_split_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:23:48.028946+00:00
-- url     : https://prove2.me/theorems/76a7b00a-bc58-5282-ae87-436457bcfc74
-- title:
--   Split bounds for the zero-discount Mellin integral
-- statement:
--   Suppose a nonnegative measurable weight G is within epsilon of one on (0,delta], with 0 < delta <= 1, and its positive Mellin integral is finite at nu0. For every 0 < nu <= nu0 the integral is finite, and after multiplying by nu it is bounded below by (1-epsilon) delta^nu and above by (1+epsilon) delta^nu plus nu times an explicit constant independent of nu.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.mellin_boundary_split_bounds (G : ℝ → ℝ) (hG : Measurable G)
    (hGn : ∀ u : ℝ, 0 < u → 0 ≤ G u)
    (δ ε ν ν₀ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hν : 0 < ν) (hν₀ : ν ≤ ν₀)
    (hI : IntegrableOn (fun u : ℝ => G u * u ^ (ν₀ - 1)) (Ioi 0))
    (hClose : ∀ u ∈ Ioc (0 : ℝ) δ, 1 - ε ≤ G u ∧ G u ≤ 1 + ε) :
    IntegrableOn (fun u : ℝ => G u * u ^ (ν - 1)) (Ioi 0) ∧
    (1 - ε) * δ ^ ν ≤ ν * (∫ u in Ioi (0 : ℝ), G u * u ^ (ν - 1)) ∧
    ν * (∫ u in Ioi (0 : ℝ), G u * u ^ (ν - 1)) ≤
      (1 + ε) * δ ^ ν + ν *
        (δ ^ (-ν₀) * (∫ u in Ioi δ, G u * u ^ (ν₀ - 1))) := by sorry
