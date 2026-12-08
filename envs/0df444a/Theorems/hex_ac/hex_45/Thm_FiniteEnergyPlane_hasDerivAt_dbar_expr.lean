-- Prove2me | Theorems.hex_ac.hex_45.Thm_FiniteEnergyPlane_hasDerivAt_dbar_expr
-- name    : FiniteEnergyPlane.hasDerivAt_dbar_expr
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T18:09:24.884563+00:00
-- url     : https://prove2.me/theorems/ac455747-e33e-5aea-90dd-f280a5f7fde2
-- title:
--   Derivative of a parametrized Cauchy-Riemann expression
-- statement:
--   Let $X$ be a real normed space, $J:X\to\mathrm{End}(X)$, $L:\mathbb{R}\to\mathcal{L}(\mathbb{C},X)$ and $B:\mathbb{R}\to X$ with $L'(0)=L_1$, $B'(0)=B_1$, and $J$ differentiable at $B(0)$. Then $\tau\mapsto L(\tau)1+J(B(\tau))\,L(\tau)i$ is differentiable at $0$ with derivative $L_1 1+DJ(B(0))B_1\,\big(L(0)i\big)+J(B(0))\,L_1 i$.
--
--   Role: the first variation of $\partial_s u+J(u)\partial_t u$ along a one-parameter family, used to identify linearizations of Cauchy–Riemann operators.
--
--   **Formalization Note** Endomorphisms are `X →L[ℝ] X`, $\mathcal{L}(\mathbb{C},X)$ is `ℂ →L[ℝ] X`, derivatives are `HasDerivAt` at `0`, and $DJ(B(0))$ is `fderiv ℝ J (B 0)`.
-- source:
--   Standard real analysis; used for Hofer, Invent. Math. 114 (1993), Theorem 17

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open Filter Topology

/-- Derivative at `0` of `τ ↦ L τ 1 + J (B τ) (L τ i)`. -/
theorem hasDerivAt_dbar_expr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X → X →L[ℝ] X) {L : ℝ → ℂ →L[ℝ] X} {B : ℝ → X} {L' : ℂ →L[ℝ] X} {B' : X}
    (hL : HasDerivAt L L' 0) (hB : HasDerivAt B B' 0) (hJ : DifferentiableAt ℝ J (B 0)) :
    HasDerivAt (fun τ => L τ 1 + J (B τ) (L τ Complex.I))
      (L' 1 + fderiv ℝ J (B 0) B' (L 0 Complex.I) + J (B 0) (L' Complex.I)) 0 := by
  sorry

end FiniteEnergyPlane
