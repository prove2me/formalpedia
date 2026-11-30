-- Prove2me | Theorems.hex_c1.hex_b2.Thm_NullConeGravity_schwarzschild_marginal_cut_expansions
-- name    : NullConeGravity.schwarzschild_marginal_cut_expansions
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T07:09:00.516177+00:00
-- url     : https://prove2.me/theorems/c1b2d09e-0cf4-515a-9cb8-9a1c58560956
-- title:
--   Schwarzschild marginal-cut null expansions
-- statement:
--   Use the regular ingoing Eddington–Finkelstein Schwarzschild chart with $M>0$, $r>0$ and $0<\theta<\pi$. Let $f(r)=1-2M/r$, $\ell=\partial_v+(f/2)\partial_r$, and $n=-\partial_r$. These vectors are null with $g(\ell,n)=-1$. Their spherical expansions are $\Theta_{(\ell)}=f/r$ and $\Theta_{(n)}=-2/r$. The raised radius differential is $\nabla r=\partial_v+f\partial_r$ and its squared norm is $g^{rr}=-r^2\Theta_{(\ell)}\Theta_{(n)}/2=f$. The chart contains $r=2M$, where the outgoing expansion and radius-gradient norm vanish and the ingoing expansion is negative. The Christoffel coefficients $\Gamma^i_{rr}$ vanish on the positive-radius chart.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E52.1 Venkatesa Chandrasekaran, arXiv:2611.34924v1, Eqs. (5.51)–(5.52a), using the already published ExactVacuumAtlas Schwarzschild ingoing Eddington–Finkelstein metric.

import Definitions.hex_2c.hex_77.Def_Atlas_Schwarzschild_Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation

open ExactVacuumAtlas ExactVacuumAtlas.Schwarzschild
open scoped BigOperators

theorem NullConeGravity.schwarzschild_marginal_cut_expansions (M v θ φ : ℝ) (hM : 0 < M) (hθ : 0 < θ) (hθπ : θ < Real.pi) :
    let f := fun r : ℝ => 1 - 2 * M / r
    let z := fun r : ℝ => ![v, r, θ, φ]
    let out := fun r : ℝ => ![1, f r / 2, 0, 0]
    let inward : Pt 4 := ![0, -1, 0, 0]
    let grad := fun r : ℝ => ![1, f r, 0, 0]
    let pair := fun (r : ℝ) (u w : Pt 4) =>
      ∑ i, ∑ j, gEF M 1 i j (z r) * u i * w j
    let expansion := fun (r : ℝ) (k : Pt 4) => 2 * k 1 / r
    (∀ r > 0,
      z r ∈ domEF ∧
      (pair r (out r) (out r) = 0 ∧ pair r inward inward = 0 ∧
        pair r (out r) inward = -1) ∧
      (∀ w : Pt 4, pair r (grad r) w = w 1) ∧
      (expansion r (out r) = f r / r ∧ expansion r inward = -2 / r) ∧
      (expansion r (out r) = 0 ↔ r = 2 * M) ∧
      (pair r (grad r) (grad r) = giEF M 1 1 1 (z r) ∧
        giEF M 1 1 1 (z r) =
          -(r^2 / 2) * (expansion r (out r) * expansion r inward)) ∧
      (∀ i : Fin 4, christoffel (gEF M 1) (giEF M 1) i 1 1 (z r) = 0)) ∧
    (z (2 * M) ∈ domEF ∧ expansion (2 * M) (out (2 * M)) = 0 ∧
      expansion (2 * M) inward < 0 ∧ giEF M 1 1 1 (z (2 * M)) = 0) := by sorry
