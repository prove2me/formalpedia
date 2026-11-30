-- Prove2me | Theorems.hex_81.hex_13.Thm_SubdetDiameter_Gauss_inner_strip
-- name    : SubdetDiameter.Gauss.inner_strip
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:54.792717+00:00
-- url     : https://prove2.me/theorems/8113ab5c-4f04-5257-9702-6b2a3239e6a1
-- title:
--   Gaussian measure of the inner $\varepsilon$-boundary layer of a fat convex cone
-- statement:
--   Let $\gamma_n$ denote the standard Gaussian measure on $\mathbb R^n$. Let $C\subseteq\mathbb R^n$ be a closed convex cone (closed under addition and non-negative scaling), and suppose the open ball of radius $\rho>0$ around a unit vector $u$ is contained in $C$. Then for every $\varepsilon>0$ the set of points of $C$ whose open $\varepsilon$-ball is not contained in $C$ satisfies
--
--   $$\gamma_n\big(\{x\in C : B(x,\varepsilon)\not\subseteq C\}\big)\ \le\ \Big(\frac{\varepsilon}{\rho}\sqrt n+\frac{\varepsilon^2}{2\rho^2}\Big)\gamma_n(C).$$
--
--   This is the Gaussian replacement of Lemma 3 of the source ($D(S_v)/\mathrm{vol}(S_v)\le\Delta^2n^3$): the inner boundary layer of a fat cone is thin relative to the cone. The proof compares $C$ with its translate $C+(\varepsilon/\rho)u$, which consists of points whose $\varepsilon$-ball lies in $C$.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 5-6, Lemma 3 (area-to-volume ratio of a simplicial spherical cone), Gaussian form

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem inner_strip (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) (hC : IsClosed C)
    (hsmul : ∀ x ∈ C, ∀ t : ℝ, 0 ≤ t → t • x ∈ C) (hadd : ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (ρ : ℝ) (hρ : 0 < ρ)
    (hball : Metric.ball u ρ ⊆ C) (ε : ℝ) (hε : 0 < ε) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) {x | x ∈ C ∧ ¬ Metric.ball x ε ⊆ C} ≤
      ENNReal.ofReal (ε / ρ * Real.sqrt n + (ε / ρ) ^ 2 / 2) *
        stdGaussian (EuclideanSpace ℝ (Fin n)) C := by sorry

end SubdetDiameter.Gauss
