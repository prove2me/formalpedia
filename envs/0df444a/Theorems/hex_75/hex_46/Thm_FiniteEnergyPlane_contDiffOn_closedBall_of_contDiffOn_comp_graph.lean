-- Prove2me | Theorems.hex_75.hex_46.Thm_FiniteEnergyPlane_contDiffOn_closedBall_of_contDiffOn_comp_graph
-- name    : FiniteEnergyPlane.contDiffOn_closedBall_of_contDiffOn_comp_graph
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T23:35:57.607822+00:00
-- url     : https://prove2.me/theorems/7546060c-2d2a-507b-b22d-cade96550ddb
-- title:
--   A C¹ section whose image under a fibrewise chart is smooth is itself smooth on the closed disk
-- statement:
--   Let $E,F$ be finite-dimensional real normed spaces, $r\in\mathbb{R}$, $\bar D$ the closed unit disk, $S=\bar D\times B_r(0)\subseteq\mathbb{C}\times E$, and $\Phi:\mathbb{C}\times E\to F$ smooth on $S$ (derivatives within $S$). Let $\xi:\mathbb{C}\to E$ be of class $C^1$ on $\bar D$ with $\xi(\bar D)\subseteq B_r(0)$, and assume that for every $z\in\bar D$ the partial derivative of $\Phi$ in the $E$-direction at $(z,\xi(z))$, $w\mapsto D\Phi(z,\xi(z))(0,w)$ (derivative within $S$), is bijective. If $z\mapsto\Phi(z,\xi(z))$ is smooth on $\bar D$, then $\xi$ is smooth on $\bar D$.
--
--   Role: transfers smoothness up to the boundary from maps written in a fibrewise chart $\Phi$ to the fields that parametrize them.
--
--   **Formalization Note** Smoothness on $\bar D$ and on $S$ is `ContDiffOn ℝ ∞` on `closedBall 0 1` and `closedBall 0 1 ×ˢ ball 0 r`; the partial derivative is `(fderivWithin ℝ Φ (closedBall 0 1 ×ˢ ball 0 r) (z, ξ z)).comp (ContinuousLinearMap.inr ℝ ℂ E)`.
-- source:
--   Standard (regularity of solutions of a fibrewise equation); cf. H. Hofer, Invent. Math. 114 (1993), § 3

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- Smoothness of a section from smoothness of its image under a fibrewise chart. Let `S` be the
product of the closed unit disk `D ⊆ ℂ` and the ball `B(0, r) ⊆ E`, and let `Φ : ℂ × E → F` be smooth
on `S` (derivatives within `S`). Let `ξ : ℂ → E` be `C¹` on `D` with values in `B(0, r)`, such that the
partial derivative of `Φ` in the `E`-direction at `(z, ξ z)` (taken within `S`) is bijective for every
`z ∈ D`. If `z ↦ Φ (z, ξ z)` is smooth on `D`, then `ξ` is smooth on `D`. -/
theorem contDiffOn_closedBall_of_contDiffOn_comp_graph {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (r : ℝ) (Φ : ℂ × E → F)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r)) (ξ : ℂ → E)
    (hξ : ContDiffOn ℝ 1 ξ (closedBall 0 1)) (hξr : Set.MapsTo ξ (closedBall 0 1) (ball 0 r))
    (hinv : ∀ z ∈ closedBall (0 : ℂ) 1, Function.Bijective
      ((fderivWithin ℝ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : E) r) (z, ξ z)).comp
        (ContinuousLinearMap.inr ℝ ℂ E)))
    (hu : ContDiffOn ℝ ∞ (fun z => Φ (z, ξ z)) (closedBall 0 1)) :
    ContDiffOn ℝ ∞ ξ (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
