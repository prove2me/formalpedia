-- Prove2me | Theorems.hex_af.hex_3a.Thm_Chemotaxis_HigherDim_lip_laplacian_sub_le_of_doubled_max
-- name    : Chemotaxis.HigherDim.lip_laplacian_sub_le_of_doubled_max
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:58.475019+00:00
-- url     : https://prove2.me/theorems/af3aaca7-9be3-508b-a39a-d7200936ba27
-- title:
--   Conditional bound on the Laplacian difference at a doubled local maximum
-- statement:
--   Let $n$ be a natural number, let $f$ and $\phi$ be real-valued functions on $\mathbb R^n$, and suppose that both functions are twice continuously differentiable at each of the points $x,y\in\mathbb R^n$. The domain is all of $\mathbb R^n$ and no boundary conditions are imposed. Let $D>0$ be a distance bound and suppose that $x\ne y$ and $r=\|x-y\|\le D$, where $\|\cdot\|$ denotes the Euclidean norm on vectors. Let $A\ge0$ be the penalty amplitude and $\lambda\ge0$ the exponential weight parameter. Let $G,H\in\mathbb R$ satisfy $\|\nabla\phi(z)\|\le G$ and $\|\nabla^2\phi(z)\|\le H$ for each $z\in\{x,y\}$, where $\nabla\phi$ is the gradient, $\nabla^2\phi$ is the Hessian, and the Hessian norm is the operator norm. Also assume the two-point bound $\|\nabla\phi(x)-\nabla\phi(y)\|\le Hr$.
--
--   The estimate is conditional on a local maximum at $(x,y)$ of the function that assigns to each pair $(u,v)\in\mathbb R^n\times\mathbb R^n$ the value $f(u)-f(v)-A\bigl(\|u-v\|-\|u-v\|^2/(4D)\bigr)\exp\bigl(\lambda(\phi(u)+\phi(v))\bigr)$. This means that there is a neighborhood of $(x,y)$ in the product space on which every such value is at most its value at $(x,y)$. With $\exp$ denoting the natural exponential and $\Delta f$ the Euclidean Laplacian of $f$, one has
--   $$
--   \Delta f(x)-\Delta f(y)\le A\exp\bigl(\lambda(\phi(x)+\phi(y))\bigr)\left[-\frac{2}{D}+\left((4+2n)\lambda H+4n\lambda^2G^2\right)r\right].
--   $$
--
--   This estimate controls the diffusion term in an argument that doubles the spatial variables to study a Lipschitz modulus. It bounds the signed difference of the Laplacians at the two maximizing points and separates the negative contribution of the quadratic modulus inside the brackets from the distance-dependent terms introduced by the exponential weight.
-- source:
--   Chemotaxis/HigherDim/ReflectionTrace.lean, lines 202-431, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_63.hex_10.Def_Chemotaxis_HigherDim_ReflectionTrace
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
open Chemotaxis
open Chemotaxis.HigherDim

theorem Chemotaxis.HigherDim.lip_laplacian_sub_le_of_doubled_max {n : ℕ}
    {f φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} {A lam D G H : ℝ}
    (hfx : ContDiffAt ℝ 2 f x) (hfy : ContDiffAt ℝ 2 f y)
    (hφx : ContDiffAt ℝ 2 φ x) (hφy : ContDiffAt ℝ 2 φ y)
    (hD : 0 < D) (hrD : ‖x - y‖ ≤ D) (hxy : x ≠ y)
    (hA : 0 ≤ A) (hlam : 0 ≤ lam)
    (hGx : ‖fderiv ℝ φ x‖ ≤ G) (hGy : ‖fderiv ℝ φ y‖ ≤ G)
    (hHx : ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H)
    (hHy : ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ H)
    (hgrad : ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ H * ‖x - y‖)
    (hmax : ∀ᶠ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      in 𝓝 (x, y),
      f p.1 - f p.2 - lipPen φ A lam D p.1 p.2 ≤
        f x - f y - lipPen φ A lam D x y) :
    Δ f x - Δ f y ≤ A * Real.exp (lam * (φ x + φ y)) *
      (-2 / D + (((4 + 2 * (n : ℝ)) * lam * H +
        4 * (n : ℝ) * lam ^ 2 * G ^ 2) * ‖x - y‖)) := by sorry
