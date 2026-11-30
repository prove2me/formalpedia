-- Prove2me | Theorems.hex_66.hex_cb.Thm_QuantumOnePCA369_PauliPCA_pruning_kept_loss
-- name    : QuantumOnePCA369.PauliPCA.pruning_kept_loss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:20:57.605089+00:00
-- url     : https://prove2.me/theorems/66cbe415-e2c9-4aa8-a38d-c36eb540859e
-- title:
--   Newly discarded mass equals the compressed pruning loss (proof of Lemma 4.3)
-- statement:
--   Let $\tilde U\in\mathbb C^{d\times w}$ have orthonormal columns, let $V\in\mathbb C^{w\times w'}$ be any matrix, and put $U=\tilde UV$, $\Pi=UU^\dagger$ and $\tilde\Pi=\tilde U\tilde U^\dagger$. Then for every vector $|x\rangle$,
--
--   $$\big\|(I-\Pi)\,\tilde\Pi\,|x\rangle\big\|_2^2=\big\|(I-VV^\dagger)\,\tilde U^\dagger|x\rangle\big\|_2^2 .$$
--
--   This is the identity $(I-\Pi_s)\tilde\Pi_s=\tilde U_s(I-V_sV_s^\dagger)\tilde U_s^\dagger$ in the proof of Lemma 4.3. There it converts the mass newly discarded at prefix $s$, the last term of the residual recursion (5), into the pruning loss $\|(I-V_sV_s^\dagger)\tilde U_s^\dagger|\psi_s\rangle\|^2$ of the compressed block. That loss is the quantity bounded by Lemma 4.2, giving equation (7).
--
--   **Formalization Note** `IsIsometry Ut` means $\tilde U^\dagger\tilde U=I$. No assumption on $V$ is needed.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 16), the step before equation (7): "Moreover, $(I-\Pi_s)\tilde\Pi_s=\tilde U_s(I-V_sV_s^\dagger)\tilde U_s^\dagger$, and hence $\|(I-\Pi_s)\tilde\Pi_s|\psi_s\rangle\|_2^2\lesssim\dots$"

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem pruning_kept_loss :
    ∀ {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype κ']
      [DecidableEq κ'] (Ut : Matrix ι κ ℂ) (V : Matrix κ κ' ℂ) (x : ι → ℂ),
      IsIsometry Ut →
      normSq2 ((1 - (Ut * V) * (Ut * V).conjTranspose).mulVec ((Ut * Ut.conjTranspose).mulVec x)) =
        normSq2 ((1 - V * V.conjTranspose).mulVec (Ut.conjTranspose.mulVec x)) := by sorry

end QuantumOnePCA369.PauliPCA
