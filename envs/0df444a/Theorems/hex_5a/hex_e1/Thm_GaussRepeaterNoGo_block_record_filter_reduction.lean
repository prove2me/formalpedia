-- Prove2me | Theorems.hex_5a.hex_e1.Thm_GaussRepeaterNoGo_block_record_filter_reduction
-- name    : GaussRepeaterNoGo.block_record_filter_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T10:07:45.449342+00:00
-- url     : https://prove2.me/theorems/5ae16975-e805-51d2-bf59-23c3a41140e9
-- title:
--   Block Choi reconstructions imply the forward-record filter witnesses
-- statement:
--   A pointwise reconstruction of the conditioned logical operation through a recordless block and a diagonal encoder filter implies the normalized overlap witnesses used in the Gaussian repeater capacity argument.
-- source:
--   https://arxiv.org/html/2606.05097v2, Theorem 1 proof, Choi and forward record simulation

import Mathlib
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsTraceClassChannel)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo

theorem block_record_filter_reduction {N K : ℕ}
    (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hSim :
  ∀ n d, 0 < d →
    ∀ (E : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
      (P : (Fin n → Fin K → ℝ) →
        OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N))
      (D : (Fin n → Fin K → ℝ) →
        OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ),
      IsTraceClassChannel E → IsTensorPowerInstr R n P → (∀ x, IsTraceClassChannel (D x)) →
      ∃ Q : (Fin n → Fin 0 → ℝ) →
          OscillatorKernel (Fin n × Fin N) → OscillatorKernel (Fin n × Fin N),
        IsTensorPowerInstr (fun _ : Fin 0 → ℝ => A) n Q ∧
        (∀ᵐ x, ∃ (w : Fin d → ℝ)
            (F : Matrix (Fin d) (Fin d) ℂ → OscillatorKernel (Fin n × Fin N))
            (G : OscillatorKernel (Fin n × Fin N) → Matrix (Fin d) (Fin d) ℂ),
          IsTraceClassChannel F ∧ IsTraceClassChannel G ∧ (∀ i, 0 ≤ w i) ∧
          (∑ i, (w i)^2) = (∑' b, (P x (E ((((d : ℝ)⁻¹ : ℝ) : ℂ) • 1)) b b).re) * (d : ℝ) ∧
          entFidelity (fun X => D x (P x (E X))) =
            entFidelity (fun X => G (Q 0 (F (fun i j => (w i : ℂ) * (w j : ℂ) * X i j)))))) :
    ∀ n d δ, 0 < d → 0 < δ → δ < 1 → IsCode R n d δ →
      ∃ (p f : (Fin n → Fin K → ℝ) → ℝ)
        (a : (Fin n → Fin K → ℝ) → Fin d → Hilbert ℕ) (h : (Fin n → Fin K → ℝ) → Fin d → ℝ),
        Integrable p ∧ Integrable f ∧ (∫ x, p x) = 1 ∧ 1 - δ ≤ ∫ x, f x ∧
        (∀ᵐ x, 0 ≤ p x ∧ (p x = 0 → f x ≤ 0)) ∧
        (∀ᵐ x, (∀ i, ‖a x i‖ ≤ 1) ∧ (∀ i, 0 ≤ h x i) ∧ (∑ i, (h x i)^2 = (d : ℝ)) ∧
          f x ≤ p x * (‖∑ i, h x i • a x i‖ / d)^2) ∧
        (∀ x, 0 < p x → ∀ ε > 0, (1 - ε) * (d : ℝ)^2 ≤ ‖∑ i, a x i‖^2 → IsCode (fun _ : Fin 0 → ℝ => A) n d ε) := by sorry

end GaussRepeaterNoGo
