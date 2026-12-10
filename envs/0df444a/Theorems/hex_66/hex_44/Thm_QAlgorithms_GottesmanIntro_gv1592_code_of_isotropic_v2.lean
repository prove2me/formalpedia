-- Prove2me | Theorems.hex_66.hex_44.Thm_QAlgorithms_GottesmanIntro_gv1592_code_of_isotropic_v2
-- name    : QAlgorithms.GottesmanIntro.gv1592_code_of_isotropic_v2
-- status  : Open
-- author  : @Max Petersen
-- created : 2026-12-10T18:13:38.064014+00:00
-- url     : https://prove2.me/theorems/664446d3-2150-534b-93f5-822ef9c28179
-- title:
--   Quantum GV: stabilizer code from an isotropic subspace (v2 re-post; see OPENDEF-REPORT)
-- statement:
--   We describe the stabilizer step in the quantum Gilbert-Varshamov bound. Let S be an isotropic subspace of the binary symplectic space of dimension n-k, with k at most n, such that every nonzero vector symplectically orthogonal to S has weight at least d, where weight counts coordinates with a nonzero component in either binary word. We claim that the common eigenspace of the corresponding commuting Pauli operators, with signs chosen so that the identity is included, is a subspace C of the n-qubit Hilbert space which is an [[n,k,d]] quantum code in the sense of the platform definitions (dimension 2^k and every operator acting on at most d-1 qubits is detectable), and moreover C is nondegenerate for errors of weight at most floor((d-1)/2): the Gram matrix of the low-weight Pauli translates of any unit codeword is nonsingular. The first assertion follows because an operator supported on fewer than d qubits expands in Pauli operators of weight below d, and each such Pauli either anticommutes with some stabilizer, hence has constant (zero) expectation on C, or lies in the symplectic orthogonal complement, hence by hypothesis only the identity can occur below weight d and its expectation is constant. Nondegeneracy follows because distinct low-weight Pauli translates have distinct syndromes with respect to the stabilizer once twice their weight is below d, so they are mutually orthogonal on C and the Gram matrix is the identity. Together with the classical isotropic witness lemma this proves Gottesman Theorem 4(1).
-- source:
--   D. Gottesman, An Introduction to Quantum Error Correction and Fault-Tolerant Quantum Computation, https://arxiv.org/abs/0904.2557v1, p.7, Theorem 4; p.10, Theorem 5 (stabilizer parameters)

import Definitions.hex_93.hex_08.Def_QAlgorithms_Defs_FTCircuit
set_option autoImplicit false
open QAlgorithms QAlgorithms.Stabilizer
open scoped Matrix
open scoped BigOperators

namespace QAlgorithms.GottesmanIntro
theorem gv1592_code_of_isotropic_v2 (n k d : ℕ)
    (S : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hiso : ∀ u ∈ S, ∀ v ∈ S, Finset.sum Finset.univ (fun q : Fin n => u.1 q * v.2 q + u.2 q * v.1 q) = 0)
    (hfin : Module.finrank (ZMod 2) S = n - k)
    (hk : k ≤ n)
    (hwt : ∀ u : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        (∀ v ∈ S, Finset.sum Finset.univ (fun q : Fin n => u.1 q * v.2 q + u.2 q * v.1 q) = 0) → u ≠ 0 →
        d ≤ (Finset.univ.filter fun q => u.1 q ≠ 0 ∨ u.2 q ≠ 0).card) :
    ∃ C : Submodule ℂ (EuclideanSpace ℂ (Qubits n)),
      IsQCode n k d C ∧ IsNondegenerate C ((d - 1) / 2) := by sorry
end QAlgorithms.GottesmanIntro
