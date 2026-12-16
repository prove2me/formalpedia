-- Prove2me | Theorems.hex_73.hex_b4.Thm_Chemotaxis_HigherDim_lip_doubled_nonpos
-- name    : Chemotaxis.HigherDim.lip_doubled_nonpos
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:58.216478+00:00
-- url     : https://prove2.me/theorems/73b40eda-fcf0-5dc3-bde5-0c6ad55400de
-- title:
--   Conditional exponentially weighted two-point bound for the Neumann problem
-- statement:
--   Let $n$ be a natural number and let $\Omega\subseteq\mathbb R^n$ be open, bounded, and connected, with closure $\overline\Omega$ and boundary $\partial\Omega$. Let $\phi$ be a real-valued $C^\infty$ function on $\mathbb R^n$ such that $\Omega=\{x\mid\phi(x)<0\}$ and $\nabla\phi(x)\ne0$ wherever $\phi(x)=0$. Let $\mu>0$ be the zeroth-order coefficient and $F\ge0$ the residual bound. Suppose that $w$ is a real-valued function on $\mathbb R^n$ of class $C^2$ on $\overline\Omega$, with $|\mu w(x)-\Delta w(x)|\le F$ for every $x\in\Omega$ and $|w(x)|\le F/\mu$ for every $x\in\overline\Omega$. Here $\Delta$ is the Euclidean Laplacian. Impose the homogeneous Neumann condition $\nabla w(x)\cdot\nabla\phi(x)=0$ for every $x\in\partial\Omega$, with the derivative of $w$ taken within $\overline\Omega$.
--
--   The bound is conditional on the following additional assumptions. Let $A,\lambda,\kappa,G,H,D,\delta,E_0$ be real parameters, with $A>0$, $\lambda\ge0$, $H\ge0$, $D>0$, $\delta>0$, and $2H<\lambda\kappa$. The amplitude is $A$, the exponential weight parameter is $\lambda$, and $\kappa$ is a lower bound for $\|\nabla\phi(x)\|^2$ at every $x\in\overline\Omega\setminus\Omega$. Write $\mathrm d\phi$ and $\mathrm d^2\phi$ for the first and second derivatives, using Euclidean norms on vectors and the associated operator norms on derivatives. At every $x\in\overline\Omega$, require $\|\mathrm d\phi(x)\|\le G$ and $\|\mathrm d^2\phi(x)\|\le H$. For every $x\in\overline\Omega\setminus\Omega$ and every $y\in\overline\Omega$, require $-H\|x-y\|^2\le\mathrm d\phi(x)[x-y]$. For every $x\in\overline\Omega$ and every $y\in\overline\Omega$, require $\|\mathrm d\phi(x)-\mathrm d\phi(y)\|\le H\|x-y\|$, the diameter bound $\|x-y\|\le D$, and the weight lower bound $E_0\le\exp\bigl(\lambda(\phi(x)+\phi(y))\bigr)$. With $\delta$ as the distance threshold, assume $2F/\mu\le AE_0(\delta/2)$ and $4F\le AE_0/D$. Finally, for every real $r<\delta$, assume $-2/D+\bigl((4+2n)\lambda H+4n\lambda^2G^2\bigr)r\le-1/D$, with $n$ viewed as a real number in this inequality.
--
--   Then for every $x\in\overline\Omega$ and every $y\in\overline\Omega$,
--   $$
--   w(x)-w(y)\le A\left(\|x-y\|-\frac{\|x-y\|^2}{4D}\right)\exp\bigl(\lambda(\phi(x)+\phi(y))\bigr).
--   $$
--
--   The estimate gives a one-sided comparison of the values of $w$ at every ordered pair of points in the closure, including boundary points, against an exponentially weighted quadratic function of their separation.
-- source:
--   Chemotaxis/HigherDim/NeumannLipschitz.lean, lines 218-357, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_63.hex_10.Def_Chemotaxis_HigherDim_ReflectionTrace
import Definitions.hex_8c.hex_45.Def_Chemotaxis_HigherDim_SmoothDomain
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open Laplacian InnerProductSpace
open scoped ContDiff BigOperators
open Chemotaxis
open Chemotaxis.HigherDim

theorem Chemotaxis.HigherDim.lip_doubled_nonpos {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {μ F : ℝ} (hμ : 0 < μ) (hF0 : 0 ≤ F)
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ 2 w (closure Ω))
    (hbc : NeumannBC Ω φ w)
    (hF : ∀ x ∈ Ω, |μ * w x - Δ w x| ≤ F)
    (hsup : ∀ x ∈ closure Ω, |w x| ≤ F / μ)
    {A lam κ G H D δ E₀ : ℝ}
    (hA : 0 < A) (hlam : 0 ≤ lam) (hH : 0 ≤ H)
    (hD : 0 < D) (hδ : 0 < δ) (hlarge : 2 * H < lam * κ)
    (hκb : ∀ x ∈ closure Ω, x ∉ Ω → κ ≤ ‖gradient φ x‖ ^ 2)
    (hGb : ∀ x ∈ closure Ω, ‖fderiv ℝ φ x‖ ≤ G)
    (hHb : ∀ x ∈ closure Ω, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ H)
    (hquad : ∀ x ∈ closure Ω, x ∉ Ω → ∀ y ∈ closure Ω,
      -(H * ‖x - y‖ ^ 2) ≤ fderiv ℝ φ x (x - y))
    (hgrad : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ H * ‖x - y‖)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖x - y‖ ≤ D)
    (hweight : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      E₀ ≤ Real.exp (lam * (φ x + φ y)))
    (hfar : 2 * F / μ ≤ A * E₀ * (δ / 2))
    (hforce : 4 * F ≤ A * E₀ / D)
    (hsmall : ∀ r : ℝ, r < δ →
      -2 / D + (((4 + 2 * (n : ℝ)) * lam * H +
        4 * (n : ℝ) * lam ^ 2 * G ^ 2) * r) ≤ -1 / D) :
    ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      w x - w y ≤ lipPen φ A lam D x y := by sorry
