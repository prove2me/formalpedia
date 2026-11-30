-- Prove2me | Theorems.hex_95.hex_52.Thm_QuantumOnePCA369_PauliPCA_pruning_residual_split
-- name    : QuantumOnePCA369.PauliPCA.pruning_residual_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:15:27.217602+00:00
-- url     : https://prove2.me/theorems/955299c5-5ea4-5226-9c4e-7caabba9e9a0
-- title:
--   Residual recursion $r_s=r_{s0}+r_{s1}+\|(I-\Pi_s)\tilde\Pi_s\psi_s\|^2$ (eq. (5) of Lemma 4.3)
-- statement:
--   Let $U_0,U_1\in\mathbb C^{2^J\times w}$ have orthonormal columns, and let
--
--   $$\tilde U=|0\rangle\langle0|\otimes U_0+|1\rangle\langle1|\otimes U_1\in\mathbb C^{2^{J+1}\times 2w}$$
--
--   be their block merge, as in lines 6 and 13 of Algorithm 4: the first qubit selects the block. Let $V\in\mathbb C^{2w\times w'}$ have orthonormal columns. Put $U=\tilde UV$ and write $\Pi=UU^\dagger$, $\tilde\Pi=\tilde U\tilde U^\dagger$, $\Pi_b=U_bU_b^\dagger$. For a vector $|x\rangle\in\mathbb C^{2^{J+1}}$ write $|x_b\rangle=(\langle b|\otimes I)|x\rangle$ for $b\in\{0,1\}$. Then
--
--   $$\big\|(I-\Pi)|x\rangle\big\|_2^2=\big\|(I-\Pi_0)|x_0\rangle\big\|_2^2+\big\|(I-\Pi_1)|x_1\rangle\big\|_2^2+\big\|(I-\Pi)\tilde\Pi|x\rangle\big\|_2^2 .$$
--
--   With $|x\rangle=|\psi_s\rangle$ this is the recursion (5) in the proof of Lemma 4.3. The residual $r_s=\|(I-\Pi_s)|\psi_s\rangle\|^2$ of the top eigenvector outside the kept subspace at prefix $s$ is the sum of the residuals $r_{s0}$ and $r_{s1}$ of its two children, plus the mass newly discarded when Algorithm 4 truncates $\tilde U_s$ to $\tilde U_sV_s$. Unrolling it over the layers bounds the total loss of Algorithm 4.
--
--   **Formalization Note** `mergeU U0 U1` is the block merge $\tilde U$, with column $b\cdot w+c$ equal to column $c$ of $U_b$. Bit strings are functions `Fin (J+1) → ZMod 2`, and $|x_b\rangle$ is `fun t => x (Fin.cons b t)`. `IsIsometry` means $A^\dagger A=I$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (pp. 15–16), equation (5): $r_s=\|(I-\tilde\Pi_s)|\psi_s\rangle\|_2^2+\|(\tilde\Pi_s-\Pi_s)|\psi_s\rangle\|_2^2=r_{s0}+r_{s1}+\|(I-\Pi_s)\tilde\Pi_s|\psi_s\rangle\|_2^2$; Algorithm 4 lines 6, 10–13

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning

namespace QuantumOnePCA369.PauliPCA

theorem pruning_residual_split :
    ∀ {J w w' : ℕ} (U0 U1 : Matrix (Bits J) (Fin w) ℂ) (V : Matrix (Fin (2 * w)) (Fin w') ℂ)
      (x : Bits (J + 1) → ℂ),
      IsIsometry U0 → IsIsometry U1 → IsIsometry V →
      normSq2 ((1 - (mergeU (J := J + 1) (J' := J) U0 U1 * V) *
          (mergeU (J := J + 1) (J' := J) U0 U1 * V).conjTranspose).mulVec x) =
        normSq2 ((1 - U0 * U0.conjTranspose).mulVec (fun t => x (Fin.cons 0 t))) +
        normSq2 ((1 - U1 * U1.conjTranspose).mulVec (fun t => x (Fin.cons 1 t))) +
        normSq2 ((1 - (mergeU (J := J + 1) (J' := J) U0 U1 * V) *
            (mergeU (J := J + 1) (J' := J) U0 U1 * V).conjTranspose).mulVec
          ((mergeU (J := J + 1) (J' := J) U0 U1 *
            (mergeU (J := J + 1) (J' := J) U0 U1).conjTranspose).mulVec x)) := by sorry

end QuantumOnePCA369.PauliPCA
