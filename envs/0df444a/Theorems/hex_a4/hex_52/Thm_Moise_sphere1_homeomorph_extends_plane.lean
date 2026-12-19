-- Prove2me | Theorems.hex_a4.hex_52.Thm_Moise_sphere1_homeomorph_extends_plane
-- name    : Moise.sphere1_homeomorph_extends_plane
-- status  : Proved
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:58:25.795784+00:00
-- url     : https://prove2.me/theorems/a452dff7-e65f-5ea2-aa0c-076ce37780dc
-- title:
--   Radial extension of homeomorphisms of $S^1$ to $\mathbb{R}^2$
-- statement:
--   Every self-homeomorphism $\psi : S^1 \to S^1$ extends to a self-homeomorphism $h : \mathbb{R}^2 \to \mathbb{R}^2$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 9 (The Schönflies theorem).

import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Moise

theorem sphere1_homeomorph_extends_plane
    (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
         Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h x.1 = (ψ x).1 := by sorry

end Moise
