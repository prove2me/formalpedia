-- Prove2me | Theorems.hex_88.hex_80.Thm_QuantumOnePCA369_PauliPCA_affine_pairwise_independent
-- name    : QuantumOnePCA369.PauliPCA.affine_pairwise_independent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:28:17.37423+00:00
-- url     : https://prove2.me/theorems/8880001e-9905-57f3-a6a5-d239769f0211
-- title:
--   Pairwise independence of $\{Ax+c\}_x$ for uniform symmetric $A$ over $\mathbb F_2$ (proof of Lemma 3.6)
-- statement:
--   Let $m\ge0$. Let $A$ be drawn uniformly from the symmetric $m\times m$ matrices $\mathrm{Sym}_m(\mathbb F_2)$, and independently let $c$ be uniform on $\mathbb F_2^m$. For any two distinct strings $x\neq x'$ in $\mathbb F_2^m$ and any targets $u,v\in\mathbb F_2^m$,
--   $$\Pr_{A,c}\big[Ax+c=u\ \text{ and }\ Ax'+c=v\big]=\frac1{4^m}.$$
--   That is, the strings $\{Ax+c\}_{x\in\mathbb F_2^m}$ are pairwise independent and each is uniform. Stated as a count,
--   $$\#\{(A,c)\in\mathrm{Sym}_m(\mathbb F_2)\times\mathbb F_2^m:\ Ax+c=u,\ Ax'+c=v\}\cdot2^m=|\mathrm{Sym}_m(\mathbb F_2)| .$$
--
--   This is the fact "the strings $\{Ax+c\}_{x}$ are pairwise independent" used in the proof of Lemma 3.6 to bound the variance of the conditional mean of a round estimate. It is what lets Algorithm 3 use only $2^{n-\ell}$ structured Pauli settings per round instead of independent uniform ones.
--
--   **Formalization Note** $\mathrm{Sym}_m(\mathbb F_2)$ is the platform type `SymF2 m`, and bit strings are `Bits m`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.6 (p. 11): "For the second term, we note that the strings $\{Ax+c\}_{x\in\mathbb F_2^{n-\ell}}$ are pairwise independent." (Algorithm 3, lines 4–5: $A_r\sim\mathrm{Unif}(\mathrm{Sym}_{n-\ell}(\mathbb F_2))$, $c_r\sim\mathrm{Unif}(\mathbb F_2^{n-\ell})$.)

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem affine_pairwise_independent :
    ∀ {m : ℕ} (x x' : Bits m), x ≠ x' → ∀ u v : Bits m,
      (Finset.univ.filter (fun p : SymF2 m × Bits m =>
        p.1.1.mulVec x + p.2 = u ∧ p.1.1.mulVec x' + p.2 = v)).card * 2 ^ m =
        Fintype.card (SymF2 m) := by sorry

end QuantumOnePCA369.PauliPCA
