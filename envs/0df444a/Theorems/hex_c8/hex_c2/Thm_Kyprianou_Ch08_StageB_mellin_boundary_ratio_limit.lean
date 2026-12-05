-- Prove2me | Theorems.hex_c8.hex_c2.Thm_Kyprianou_Ch08_StageB_mellin_boundary_ratio_limit
-- name    : Kyprianou.Ch08.StageB.mellin_boundary_ratio_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:28:44.001433+00:00
-- url     : https://prove2.me/theorems/c8c29b66-55f0-5cb4-844a-7830c826ad16
-- title:
--   Ratio of positive Mellin integrals at zero discount
-- statement:
--   For two measurable nonnegative weights tending to one from the right at zero and each having a finite Mellin integral at some positive exponent, both integrals are eventually finite, the denominator is eventually positive, and their ratio tends to one.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Theorem 8.12 (zero-discount supporting result).

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.mellin_boundary_ratio_limit (G₁ G₂ : ℝ → ℝ) (hm₁ : Measurable G₁) (hm₂ : Measurable G₂)
    (hn₁ : ∀ u : ℝ, 0 < u → 0 ≤ G₁ u) (hn₂ : ∀ u : ℝ, 0 < u → 0 ≤ G₂ u)
    (h₁ : Tendsto G₁ (𝓝[>] (0 : ℝ)) (𝓝 1))
    (h₂ : Tendsto G₂ (𝓝[>] (0 : ℝ)) (𝓝 1))
    (ν₁ ν₂ : ℝ) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hI₁ : IntegrableOn (fun u : ℝ => G₁ u * u ^ (ν₁ - 1)) (Ioi 0))
    (hI₂ : IntegrableOn (fun u : ℝ => G₂ u * u ^ (ν₂ - 1)) (Ioi 0)) :
    (∀ᶠ ν : ℝ in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun u : ℝ => G₁ u * u ^ (ν - 1)) (Ioi 0) ∧
      IntegrableOn (fun u : ℝ => G₂ u * u ^ (ν - 1)) (Ioi 0) ∧
      0 < ∫ u in Ioi (0 : ℝ), G₂ u * u ^ (ν - 1)) ∧
    Tendsto (fun ν : ℝ =>
      (∫ u in Ioi (0 : ℝ), G₁ u * u ^ (ν - 1)) /
      (∫ u in Ioi (0 : ℝ), G₂ u * u ^ (ν - 1))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by sorry
