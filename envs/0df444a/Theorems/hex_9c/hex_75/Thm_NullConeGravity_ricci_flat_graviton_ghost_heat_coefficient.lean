-- Prove2me | Theorems.hex_9c.hex_75.Thm_NullConeGravity_ricci_flat_graviton_ghost_heat_coefficient
-- name    : NullConeGravity.ricci_flat_graviton_ghost_heat_coefficient
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T08:23:11.933576+00:00
-- url     : https://prove2.me/theorems/9c75886c-5c5a-5b83-b046-f5f38f3637f6
-- title:
--   The Ricci-flat graviton and ghost bulk heat coefficient
-- statement:
--   For a four-dimensional algebraic Riemann tensor with vanishing Ricci contraction, take the Euclidean orthonormal curvature actions for a symmetric tensor and a vector. The symmetric tensor fiber has trace of the identity $10$, its curvature trace is $-6\mathcal K$ and its potential-square trace is $3\mathcal K$, where $\mathcal K=R_{ijkl}R_{ijkl}$. For the vector the identity trace is $4$, the curvature trace is $-\mathcal K$, and the Ricci potential vanishes. Substituting these traces into the local Ricci-flat $a_4$ expression gives a graviton coefficient of $19/18$ and a vector coefficient of $-11/180$, with $\mathcal K/(4\pi)^2$ factored out. The graviton and vector ghost pair together give $53/45$.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E67.3 Venkatesa Chandrasekaran, arXiv:2611.34924v1, Eq. (5.67c). Local Seeley–DeWitt formula and spin-two normalization from Vassilevich, arXiv:hep-th/0306138, Eq. (4.28) and Table 1. The algebraic curvature data type uses the published Physlib curvature definitions.

import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
open GeneralRelativity
open scoped BigOperators Kronecker

theorem NullConeGravity.ricci_flat_graviton_ghost_heat_coefficient (R : RiemannTensor 4)
    (hRicci : ∀ i j, (∑ k : Fin 4, R.comp k i k j) = 0) :
    let V := Fin 4
    let VV := V × V
    let swap : Matrix VV VV ℝ := Matrix.of fun p q => if p.swap = q then 1 else 0
    let proj : Matrix VV VV ℝ := (1 / 2 : ℝ) • (1 + swap)
    let Sym := LinearMap.range proj.mulVecLin
    let restrict := fun A : Matrix VV VV ℝ =>
      proj.mulVecLin.rangeRestrict.comp (A.mulVecLin.comp Sym.subtype)
    let curvature := ∑ i, ∑ j, ∑ k, ∑ l, (R.comp i j k l)^2
    let omegaV := fun a b : V => Matrix.of fun i j => R.comp a b i j
    let omegaS := fun a b => omegaV a b ⊗ₖ (1 : Matrix V V ℝ) +
      (1 : Matrix V V ℝ) ⊗ₖ omegaV a b
    let endV : Matrix V V ℝ := Matrix.of fun i j => ∑ k, R.comp k i k j
    let endS : Matrix VV VV ℝ :=
      Matrix.of fun p q => R.comp p.1 q.1 p.2 q.2 + R.comp p.1 q.2 p.2 q.1
    let trEV := Matrix.trace (endV * endV)
    let trES := LinearMap.trace ℝ Sym (restrict (endS * endS))
    let trCurvV := ∑ a, ∑ b, Matrix.trace (omegaV a b * omegaV a b)
    let trCurvS := ∑ a, ∑ b,
      LinearMap.trace ℝ Sym (restrict (omegaS a b * omegaS a b))
    let heatV := (2 * curvature * Matrix.trace (1 : Matrix V V ℝ) +
      180 * trEV + 30 * trCurvV) / 360
    let heatS := (2 * curvature * LinearMap.trace ℝ Sym (1 : Sym →ₗ[ℝ] Sym) +
      180 * trES + 30 * trCurvS) / 360
    (∀ v : VV → ℝ, v ∈ Sym ↔ ∀ p, v p.swap = v p) ∧
    LinearMap.trace ℝ Sym (1 : Sym →ₗ[ℝ] Sym) = 10 ∧
    Matrix.trace (1 : Matrix V V ℝ) = 4 ∧
    (∀ a b, proj * omegaS a b = omegaS a b * proj) ∧
    (∀ (v : Sym) (p : VV), ((restrict endS v : Sym) : VV → ℝ) p =
      2 * ∑ q : VV, R.comp p.1 q.1 p.2 q.2 * (v : VV → ℝ) q) ∧
    trEV = 0 ∧ trES = 3 * curvature ∧
    trCurvV = -curvature ∧ trCurvS = -6 * curvature ∧
    heatS = (19 / 18 : ℝ) * curvature ∧ heatV = -(11 / 180 : ℝ) * curvature ∧
    (heatS - 2 * heatV) / (4 * Real.pi)^2 = (53 / (45 * (4 * Real.pi)^2)) * curvature := by sorry
