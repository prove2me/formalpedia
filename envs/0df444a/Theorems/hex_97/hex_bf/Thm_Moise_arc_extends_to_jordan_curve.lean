-- Prove2me | Theorems.hex_97.hex_bf.Thm_Moise_arc_extends_to_jordan_curve
-- name    : Moise.arc_extends_to_jordan_curve
-- status  : Open
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T21:00:01.759796+00:00
-- url     : https://prove2.me/theorems/97bf7ebe-62b6-5cfe-89f2-486032072103
-- title:
--   Extension of a topological arc in $\mathbb{R}^2$ to a simple closed curve
-- statement:
--   Every topological arc $\alpha : [0,1] \to \mathbb{R}^2$ is contained in a simple closed curve $\gamma(S^1) \subseteq \mathbb{R}^2$.
-- source:
--   E. E. Moise, Geometric Topology in Dimensions 2 and 3, Springer GTM 47, 1977, Chapter 9, Problem Set 9, Problem 10, p. 70.

import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Moise

theorem arc_extends_to_jordan_curve
    (α : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2))
    (hα : Continuous α) (hinj : Function.Injective α) :
    ∃ γ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2),
      Continuous γ ∧ Function.Injective γ ∧ Set.range α ⊆ Set.range γ := by sorry

end Moise
