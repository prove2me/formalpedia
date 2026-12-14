-- Prove2me | Theorems.hex_c5.hex_6b.Thm_GaussRepeaterNoGo_homodyne_reset_gaussian_conditional_state
-- name    : GaussRepeaterNoGo.homodyne_reset_gaussian_conditional_state
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:02:28.803125+00:00
-- url     : https://prove2.me/theorems/c56b2c76-bf41-58ae-aa9b-bc64786f33a9
-- title:
--   Gaussian conditional state of a homodyne instrument with vacuum reset
-- statement:
--   Let $\rho$ be a density operator on a finite multimode Fock space with a Gaussian Weyl characteristic function of mean $d$ and symmetric covariance $V$. Let $H$ detect the position quadrature of mode $j$ and reset that mode to vacuum. Write $k=(j,0)$ and assume $v=V_{kk}>0$. For almost every real outcome $x$, the normalized output $H_x(\rho)/p(x)$ is a density, where $p(x)=(\pi v)^{-1/2}\exp(-(x-d_k)^2/v)$. For a probe $\xi$, let $w$ be its restriction with both coordinates of mode $j$ set to zero, and put $a=(Vw)_k$. The characteristic function of this density is, simultaneously for every $\xi$,
--   $$\exp\!\left[-\frac{w^TVw+\xi_{j,0}^2+\xi_{j,1}^2-a^2/v}{4}+i\left(d^Tw+\frac{a(x-d_k)}{v}\right)\right].$$
--   The formula gives the mean shift and Schur-complement covariance of a conditioned Gaussian branch, including the variance of the reset mode.
-- source:
--   https://arxiv.org/html/2606.05097v2, Preliminaries (Gaussian operations) and proof of Theorem 1 (conditioned Gaussian branches)

import Mathlib
import Definitions.hex_ec.hex_89.Def_GaussRepeaterNoGo_Bosonic

open MeasureTheory Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity IsTraceClass tensorApply)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel oscillatorCharacteristic oscillatorWeylKernel)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)

namespace GaussRepeaterNoGo

theorem homodyne_reset_gaussian_conditional_state {I : Type} [Fintype I] [DecidableEq I] (j : I)
    (H : (Fin 1 → ℝ) → OscillatorKernel I → OscillatorKernel I) (hH : IsHomodyneReset j H)
    (ρ : State (Occupation I)) (V : Matrix (I × Fin 2) (I × Fin 2) ℝ) (hV : V.transpose = V)
    (d : I × Fin 2 → ℝ) (hv : 0 < V (j,0) (j,0))
    (hρ : ∀ ξ, oscillatorCharacteristic ρ.coefficients ξ =
      Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ))) :
    ∀ᵐ x : Fin 1 → ℝ,
      let k : I × Fin 2 := (j,0)
      let v := V k k
      let p := (Real.sqrt (Real.pi * v))⁻¹ * Real.exp (-(x 0 - d k)^2 / v)
      IsDensity (p⁻¹ • H x ρ.coefficients) ∧
      ∀ ξ : I × Fin 2 → ℝ,
        let w := fun a : I × Fin 2 => if a.1 = j then 0 else ξ a
        let α := (V *ᵥ w) k
        oscillatorCharacteristic (p⁻¹ • H x ρ.coefficients) ξ =
          Complex.exp (-(((w ⬝ᵥ (V *ᵥ w) + ξ (j,0)^2 + ξ (j,1)^2 - α^2 / v) : ℝ) : ℂ) / 4 +
            Complex.I * (((d ⬝ᵥ w + α * (x 0 - d k) / v) : ℝ) : ℂ)) := by sorry

end GaussRepeaterNoGo
