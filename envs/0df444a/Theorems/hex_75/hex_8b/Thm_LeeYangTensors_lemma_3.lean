-- Prove2me | Theorems.hex_75.hex_8b.Thm_LeeYangTensors_lemma_3
-- name    : LeeYangTensors.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:50.411639+00:00
-- url     : https://prove2.me/theorems/758b7979-c291-5b9e-a3af-05de2f1945fd
-- title:
--   Lemma 3: equatorial post-selection preserves $LY(r)$ for $r\ge1$
-- statement:
--   Let $r\ge1$ and let $|\psi\rangle\in LY(r)$ be an $n$-qubit state vector. For every qubit $i$ and every angle $\theta\in[0,2\pi)$, the post-selective equatorial measurement $M_\theta$ of qubit $i$, which applies $|\theta\rangle\langle\theta|$ with $|\theta\rangle=(|0\rangle+e^{i\theta}|1\rangle)/\sqrt2$ to qubit $i$ and discards it, satisfies
--
--   $$
--   M_\theta|\psi\rangle\in LY(r)\quad\text{or}\quad M_\theta|\psi\rangle=0 .
--   $$
--
--   Measurements in the Pauli $X$ and $Y$ bases are of this form, so Lee-Yang states with $r\ge1$ are closed under such post-selected measurements.
--
--   **Formalization Note** The number of qubits is written $k+1$ (a qubit to measure must exist); the result has $k$ indices.
--
--   Differences from the source:
--   - encoding: n-qubit state, qubit i → tensor with k + 1 indices, i : Fin (k+1); reason: the measured qubit must exist, so n ≥ 1; every n ≥ 1 is k + 1
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 3, p. 6 (with Eq. (8), p. 5)

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit

open Real

namespace LeeYangTensors

theorem lemma_3 {k : ℕ} (r : ℝ) (hr : 1 ≤ r) (ψ : Tensor (k + 1)) (hψ : IsLY r ψ)
    (i : Fin (k + 1)) (θ : ℝ) (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    IsLY r (equatorialMeasure θ i ψ) ∨ equatorialMeasure θ i ψ = 0 := by sorry

end LeeYangTensors
