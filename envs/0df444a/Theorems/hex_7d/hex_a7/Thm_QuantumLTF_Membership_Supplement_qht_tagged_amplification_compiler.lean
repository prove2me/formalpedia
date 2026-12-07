-- Prove2me | Theorems.hex_7d.hex_a7.Thm_QuantumLTF_Membership_Supplement_qht_tagged_amplification_compiler
-- name    : QuantumLTF.Membership.Supplement.qht_tagged_amplification_compiler
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T11:43:41.918272+00:00
-- url     : https://prove2.me/theorems/7da7d89d-86af-50df-b7c3-520dee93beae
-- title:
--   Elementary-gate compiler for real odd singular-value amplification on degree-tagged inputs
-- statement:
--   Given a tag-preserving circuit, use the projection onto all-zero input sample and work registers and the projection onto the all-zero output work register. Compile the real odd singular-value transform for this projected unitary. Each tag has one input column, so the real overlap with its normalized successful state equals the polynomial value at the column norm. The gate bound is linear in polynomial degree and in the cost of the circuit and projector tests.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, arXiv:2510.04929, Lemmas 21–27. Formalization for Theorem 5.2 of arXiv:2609.40331.

import Mathlib
import Definitions.hex_7a.hex_73.Def_Section5Verified_HermiteTaggedPreparation
import Definitions.hex_d5.hex_1c.Def_QAlgorithms_Defs_Hamiltonian
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Thm49Primitives Polynomial
open scoped InnerProductSpace
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.qht_tagged_amplification_compiler :
    ∃ K : ℝ, 0 < K ∧
      ∀ (q a : ℕ) (A : Circuit gates12 (q+(q+a))), qhtPreservesTag A →
      ∀ (m : ℕ) (p : ℝ[X]), p.natDegree = 2*m+1 →
      HasParity (p.map Complex.ofRealHom) (2*m+1) →
      (∀ x ∈ Set.Icc (-1:ℝ) 1, |p.eval x| ≤ 1) →
      ∃ a₀ : ℕ, ∀ a' : ℕ, a₀ ≤ a' →
        ∃ P : Circuit gates12 (q+(q+a')),
          (P.size:ℝ) ≤ K*(m+1)*(A.size+2*q+a+1) ∧ qhtPreservesTag P ∧
          ∀ k : ℕ, k < 2^q → 0 < ‖qhtGoodSamples A k‖ →
            (⟪act P.unitary (qhtTagInput q a' k),
                qhtTagOutput q a' k (((‖qhtGoodSamples A k‖:ℂ)⁻¹) • qhtGoodSamples A k)⟫_ℂ).re =
              p.eval ‖qhtGoodSamples A k‖ := by sorry
