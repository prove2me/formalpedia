-- Prove2me | Theorems.hex_4c.hex_5b.Thm_Moise_jordan_curve_isTame
-- name    : Moise.jordan_curve_isTame
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T20:59:40.776547+00:00
-- url     : https://prove2.me/theorems/4c5b5a74-5420-587b-b6db-8916b120fd55
-- title:
--   Every simple closed curve in $\mathbb{R}^2$ is tame
-- statement:
--   Every simple closed curve $\gamma(S^1) \subseteq \mathbb{R}^2$ is tame in $\mathbb{R}^2$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 10, Theorem 5, p. 72.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7a.hex_b5.Def_Moise_Tame2D

namespace Moise

theorem jordan_curve_isTame
    (γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
    (hγ : Continuous γ) (hinj : Function.Injective γ) :
    IsTameInPlane (Set.range γ) := by sorry

end Moise
