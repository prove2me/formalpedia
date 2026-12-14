-- Prove2me | Theorems.hex_73.hex_a1.Thm_GaussRepeaterNoGo_repeater_conditioned_probe_operator_factor
-- name    : GaussRepeaterNoGo.repeater_conditioned_probe_operator_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T12:15:52.924244+00:00
-- url     : https://prove2.me/theorems/73a1a9e1-528d-5d6e-9191-a194385ed4c1
-- title:
--   Exact pure-loss factorization of each conditioned Gaussian repeater probe
-- statement:
--   At positive product transmissivity, the joint output and reference state of a Gaussian probe to the actual repeater is, for almost every full record, a positive scalar multiple of a state obtained by pure loss and a receiver channel.
-- source:
--   https://arxiv.org/html/2606.05097v2, proof of Theorem 1

import Mathlib
import Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace

open Matrix MeasureTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsTraceClassChannel tensorApply)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorCovariance OscillatorKernel oscillatorCharacteristic)

namespace GaussRepeaterNoGo
theorem repeater_conditioned_probe_operator_factor {N s K : ℕ} (γ : Fin (s+2) → ℝ)
    (hγ : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1) (hη : 0 < ∏ i, γ i)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hA : IsPureLoss N (∏ i, γ i) A)
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hR : IsGaussianRepeaterChain N s γ K R)
    (ρ : State (Occupation (Fin N) × Occupation (Fin N)))
    (V : OscillatorCovariance (Fin N ⊕ Fin N)) (hV : V.transpose = V)
    (d : (Fin N ⊕ Fin N) × Fin 2 → ℝ)
    (hρ : ∀ ξ, oscillatorCharacteristic
      (ρ.coefficients.submatrix (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)
        (Equiv.sumArrowEquivProdArrow (Fin N) (Fin N) ℕ)) ξ =
      Complex.exp (-(1/4 : ℂ) * ((ξ ⬝ᵥ (V *ᵥ ξ) : ℝ) : ℂ) + Complex.I * ((d ⬝ᵥ ξ : ℝ) : ℂ))) :
    ∀ᵐ x, ∃ (p : ℝ) (σ : State (Occupation (Fin N) × Occupation (Fin N)))
      (T : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)),
      0 < p ∧ IsTraceClassChannel T ∧ tensorApply (R x) ρ.coefficients =
        (p : ℂ) • tensorApply T (tensorApply A σ.coefficients) := by sorry
end GaussRepeaterNoGo
