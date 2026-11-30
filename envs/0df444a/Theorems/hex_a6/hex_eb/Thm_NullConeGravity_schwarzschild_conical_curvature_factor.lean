-- Prove2me | Theorems.hex_a6.hex_eb.Thm_NullConeGravity_schwarzschild_conical_curvature_factor
-- name    : NullConeGravity.schwarzschild_conical_curvature_factor
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T08:07:36.478796+00:00
-- url     : https://prove2.me/theorems/a6eb5b03-3a74-5031-b5cd-660f58b88dd4
-- title:
--   The round Schwarzschild conical curvature factor
-- statement:
--   In the regular ingoing Eddington–Finkelstein Schwarzschild chart, let $f=1-2M/r$, $\ell=\partial_v+(f/2)\partial_r$, and $n=-\partial_r$. They are null and $g(\ell,n)=-1$. On each round cut with screen metric $q$, the null second fundamental forms are $K^{(\ell)}=(f/(2r))q$ and $K^{(n)}=-q/r$, the ambient null-normal Riemann contraction is $R_{\ell n\ell n}=-2M/r^3$, and the intrinsic scalar curvature is $R[q]=2/r^2$. Hence $2K^{(\ell)ab}K^{(n)}_{ab}-2R_{\ell n\ell n}=R[q]+2\Theta_{(\ell)}\Theta_{(n)}$. At the marginal cut $r=R=2M$ the outgoing form vanishes. The round area and scalar curvature integrals at that cut are $4\pi R^2$ and $8\pi$.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E67.2 Venkatesa Chandrasekaran, arXiv:2611.34924v1, Eq. (5.67b) and the round curvature integral in Eq. (5.67c). Uses the published ExactVacuumAtlas ingoing Schwarzschild metric, the accepted marginal-cut theorem, and the Physlib coordinate curvature definitions.

import Definitions.hex_2c.hex_77.Def_Atlas_Schwarzschild_Defs
import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
open ExactVacuumAtlas ExactVacuumAtlas.Schwarzschild GeneralRelativity Filter Set
open scoped BigOperators Interval Topology

theorem NullConeGravity.schwarzschild_conical_curvature_factor (M : ℝ) (hM : 0 < M) :
    let R := 2 * M
    (∀ x ∈ domEF,
      let r := x 1
      let s : Pt 2 := ![x 2, x 3]
      let aidx := fun i : Fin 2 => i.natAdd 2
      let lift := fun y : Pt 2 => ![x 0, r, y 0, y 1]
      let g := fun y i j => gEF M 1 i j y
      let gi := fun y i j => giEF M 1 i j y
      let q := fun y i j => g (lift y) (aidx i) (aidx j)
      let qi := fun y i j => gi (lift y) (aidx i) (aidx j)
      let ell : Pt 4 := ![1, (1 - 2 * M / r) / 2, 0, 0]
      let inward : Pt 4 := ![0, -1, 0, 0]
      let pair := fun k h : Pt 4 => ∑ i, ∑ j, g x i j * k i * h j
      let K := fun (k : Pt 4) a b =>
        -(∑ i, ∑ j, g x i j * k i *
          CoordinateCurvature.christoffel g gi x j (aidx a) (aidx b))
      let expansion := fun k => ∑ a, ∑ b, qi s a b * K k a b
      let mixed := ∑ a, ∑ b, ∑ c, ∑ d, qi s a c * qi s b d * K ell a b * K inward c d
      let lowered := fun a b c d =>
        ∑ i, g x a i * CoordinateCurvature.riemann g gi x i b c d
      let normalR := ∑ a, ∑ c, ell a * ell c *
        (∑ b, inward b * (∑ d, inward d * lowered a b c d))
      let scalar := CoordinateCurvature.ricciScalar q qi s
      (pair ell ell = 0 ∧ pair inward inward = 0 ∧ pair ell inward = -1) ∧
      (∀ a b, (∑ c, qi s a c * q s c b) = if a = b then 1 else 0) ∧
      (∀ a b, K ell a b = ((1 - 2 * M / r) / (2 * r)) * q s a b ∧
        K inward a b = (-1 / r) * q s a b) ∧
      (expansion ell = (1 - 2 * M / r) / r ∧ expansion inward = -2 / r) ∧
      scalar = 2 / r^2 ∧
      Real.sqrt (Matrix.det (Matrix.of (q s))) = r^2 * Real.sin (x 2) ∧
      normalR = -(2 * M) / r^3 ∧
      2 * mixed - 2 * normalR = scalar + 2 * expansion ell * expansion inward ∧
      (r = R → (∀ a b, K ell a b = 0) ∧ normalR = -1 / r^2 ∧
        2 * mixed - 2 * normalR = scalar)) ∧
    (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..2 * Real.pi, R^2 * Real.sin θ) =
      (4 * Real.pi) * R^2 ∧
    (∫ θ in (0 : ℝ)..Real.pi, ∫ _φ in (0 : ℝ)..2 * Real.pi,
      (2 / R^2) * (R^2 * Real.sin θ)) = 8 * Real.pi := by sorry
