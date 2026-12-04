-- Prove2me | Theorems.hex_a0.hex_51.Thm_HKOT23_PureTomography_coherent_decoder_output_law
-- name    : HKOT23.PureTomography.coherent_decoder_output_law
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T19:02:24.813174+00:00
-- url     : https://prove2.me/theorems/a05104aa-a9f4-530e-aa7a-a9178ac5a10f
-- title:
--   A coherent reversible decoder realizes the finite tomography probability law
-- statement:
--   Suppose the clean seed-and-sample amplitudes equal a uniform seed amplitude times the product of the selected single-copy amplitudes. Applying the reversible decoder coherently gives exactly the finite tomography output probability for every event on the normalized estimate. The statement exposes the clean workspace condition and permits any global phase on the uniform seed.
-- source:
--   Haah, Kothari, O’Donnell and Tang, arXiv:2302.14066v2, Appendix C, computational-basis outcomes and deterministic reconstruction. Coherent finite-register realization used by Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.6.

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Matrix

open Classical in
theorem HKOT23.PureTomography.coherent_decoder_output_law
    {b m : ℕ} (P : HKOT23.PureTomography b m) (u : EuclideanSpace ℂ (Qubits b))
    (c : ℂ) (hc : Complex.normSq c = (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹)
    (ψ : EuclideanSpace ℂ (Qubits (P.seedBits+m*b+P.workspace)))
    (hψ : ∀ r x, ψ (P.input r x) = c * ∏ j, act (P.basisCircuit r j).unitary u (x j))
    (hclean : ∀ z, (¬ ∃ r x, P.input r x = z) → ψ z = 0)
    (E : EuclideanSpace ℂ (Qubits b) → Prop) :
    probEvent (act P.post.unitary ψ) (fun z => E (P.estimate z)) = P.probability u E := by sorry
