-- Prove2me | Theorems.hex_a2.hex_ff.Thm_FiniteEnergyPlane_fderiv_mobius_family_zero
-- name    : FiniteEnergyPlane.fderiv_mobius_family_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:50:24.950508+00:00
-- url     : https://prove2.me/theorems/a2ffbb55-4733-5b8c-97d8-4c8972cee159
-- title:
--   Parameter derivative of the disk automorphisms at the identity
-- statement:
--   For $p\in\mathbb{R}^3$ let $a(p)=p_0+ip_1$ and $\Phi_p(z)=e^{ip_2}(z-a(p))/(1-\overline{a(p)}z)$. For $z\in\mathbb{C}$ with $|z|\le1$ and $h\in\mathbb{R}^3$, the derivative of $p\mapsto\Phi_p(z)$ at $p=0$ in direction $h$ is
--   $$-h_0\,(1-z^2)-h_1\,i(1+z^2)+h_2\,iz .$$
--
--   Role: identifies the infinitesimal disk automorphisms $1-z^2$, $i(1+z^2)$, $iz$ as the parameter derivatives of the standard family at the identity.
--
--   **Formalization Note** The derivative is `fderiv ℝ (fun p : Fin 3 → ℝ => …) 0 h`.
-- source:
--   Standard

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- Derivative in the parameter, at the identity `p = 0`, of the family `p ↦ e^{i p₂} (z - a) / (1 - ā z)`, `a = p₀ + i p₁`, evaluated at a point `z` of the closed unit disk: it is `-h₀ (1 - z²) - h₁ i (1 + z²) + h₂ i z`. -/
theorem fderiv_mobius_family_zero (z : ℂ) (hz : ‖z‖ ≤ 1) (h : Fin 3 → ℝ) :
    fderiv ℝ (fun p : Fin 3 → ℝ =>
      Complex.exp ((p 2 : ℂ) * Complex.I) *
        ((z - ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)) /
          (1 - (starRingEnd ℂ) ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) * z))) 0 h =
      -(h 0 : ℂ) * (1 - z ^ 2) - (h 1 : ℂ) * (Complex.I * (1 + z ^ 2)) +
        (h 2 : ℂ) * (Complex.I * z) := by
  sorry

end FiniteEnergyPlane
