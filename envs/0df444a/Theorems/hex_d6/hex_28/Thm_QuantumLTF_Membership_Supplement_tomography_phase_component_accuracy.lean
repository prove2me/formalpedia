-- Prove2me | Theorems.hex_d6.hex_28.Thm_QuantumLTF_Membership_Supplement_tomography_phase_component_accuracy
-- name    : QuantumLTF.Membership.Supplement.tomography_phase_component_accuracy
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T17:38:16.211061+00:00
-- url     : https://prove2.me/theorems/d628019b-6e52-55a2-97c8-c9af7e87c260
-- title:
--   Restricted real and imaginary component error from tomography fidelity
-- statement:
--   Suppose unit complex vectors have overlap in absolute value at least one minus the fidelity tolerance. On a distinguished injection of coordinates the target vector is real. There is a unit complex phase such that both restricted real and imaginary parts of the estimate are within the square root of twice the tolerance of the corresponding scalar multiples of that real target. The two component bounds supply the input for real-direction selection.
-- source:
--   Supporting estimate for Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6 proof, with the overlap convention of the HKOT23 finite-precision interface.

import Mathlib

set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.tomography_phase_component_accuracy
    {ι : Type} [Fintype ι] {n : ℕ} (e : Fin n ↪ ι)
    (w : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℂ ι)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hreal : ∀ i, u (e i) = (w i : ℂ))
    (τ : ℝ) (hτ : 0 ≤ τ) (hτ' : τ < 1) (hfid : 1-τ ≤ ‖inner ℂ u v‖) :
    ∃ α β : ℝ, α^2+β^2=1 ∧
      ‖(WithLp.toLp 2 fun i : Fin n => (v (e i)).re) - α • w‖ ≤ Real.sqrt (2*τ) ∧
      ‖(WithLp.toLp 2 fun i : Fin n => (v (e i)).im) - β • w‖ ≤ Real.sqrt (2*τ) := by sorry
