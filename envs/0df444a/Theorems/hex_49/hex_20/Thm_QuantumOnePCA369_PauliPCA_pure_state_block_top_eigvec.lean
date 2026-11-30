-- Prove2me | Theorems.hex_49.hex_20.Thm_QuantumOnePCA369_PauliPCA_pure_state_block_top_eigvec
-- name    : QuantumOnePCA369.PauliPCA.pure_state_block_top_eigvec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:30:58.890862+00:00
-- url     : https://prove2.me/theorems/49206569-a585-4ee4-80cc-73900cba23a2
-- title:
--   Pure $\rho$: $\rho_s=|\psi_s\rangle\langle\psi_s|$ and $\psi_s$ is its top eigenvector
-- statement:
--   Let $|\psi\rangle$ be a vector on a bipartite index set $A\times B$ (with $B$ finite), let $\rho=|\psi\rangle\langle\psi|$ be the corresponding pure (unnormalized) state, and fix a prefix $s\in A$. Write
--
--   $$\rho_s=(\langle s|\otimes I)\,\rho\,(|s\rangle\otimes I),\qquad|\psi_s\rangle=(\langle s|\otimes I)|\psi\rangle .$$
--
--   Then:
--
--   1. $\rho_s=|\psi_s\rangle\langle\psi_s|$;
--   2. $\rho_s|\psi_s\rangle=\langle\psi_s|\psi_s\rangle\,|\psi_s\rangle$;
--   3. for every vector $w$, $\langle w|\rho_s|w\rangle\le\langle\psi_s|\psi_s\rangle\,\langle w|w\rangle$.
--
--   So in the pure case $|\psi_s\rangle$ is a top eigenvector of the post-measurement block $\rho_s$, with eigenvalue $\|\psi_s\|^2$. This is the property that lets pure-state tomography reconstruct $|\psi_s\rangle$ recursively from the top eigenvectors of the blocks. It fails for mixed states (`post_measurement_top_eigvec_orthogonal`), which is why the paper maintains subspaces instead.
--
--   **Formalization Note** The block is the matrix $(i,j)\mapsto\rho_{(s,i),(s,j)}$ and $|\psi\rangle\langle\psi|$ is `vecMulVec ψ (star ψ)`. Item 3 is stated for real parts of the quadratic forms, which are real since the matrix is Hermitian.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 1.1 "Our Techniques" (p. 3): "In [GGH+26], their algorithm seeks to directly reconstruct $|\psi_s\rangle$ using $|\psi_{s0}\rangle$ and $|\psi_{s1}\rangle$. However, to do so, their algorithm crucially leverages the purity of $\rho$. This is because when $\rho$ is pure, it holds that $\rho_s=|\psi_s\rangle\langle\psi_s|$ for all $s$. Thus, to recover $|\psi_s\rangle$, it suffices to recursively solve the same quantum PCA problem on a smaller scale." Here $\rho_s=(\langle s|\otimes I)\rho(|s\rangle\otimes I)$ and $|\psi_s\rangle=(\langle s|\otimes I)|\psi\rangle$.

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem pure_state_block_top_eigvec :
    ∀ {α β : Type} [Fintype β] (ψ : α × β → ℂ) (s : α), (Matrix.of fun i j => vecMulVec ψ (star ψ) (s, i) (s, j) : Matrix β β ℂ) = vecMulVec (fun i => ψ (s, i)) (star fun i => ψ (s, i)) ∧ (Matrix.of fun i j => vecMulVec ψ (star ψ) (s, i) (s, j) : Matrix β β ℂ) *ᵥ (fun i => ψ (s, i)) = (star (fun i => ψ (s, i)) ⬝ᵥ (fun i => ψ (s, i))) • (fun i => ψ (s, i)) ∧ ∀ w : β → ℂ, (star w ⬝ᵥ ((Matrix.of fun i j => vecMulVec ψ (star ψ) (s, i) (s, j) : Matrix β β ℂ) *ᵥ w)).re ≤ (star (fun i => ψ (s, i)) ⬝ᵥ (fun i => ψ (s, i))).re * (star w ⬝ᵥ w).re := by sorry

end QuantumOnePCA369.PauliPCA
