-- Prove2me | Theorems.hex_a0.hex_33.Thm_CliffordCert_Optimal_UB_label_symplectic_basis_extension
-- name    : CliffordCert.Optimal.UB.label_symplectic_basis_extension
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:42:45.118982+00:00
-- url     : https://prove2.me/theorems/a033cbce-804f-5ce0-b160-20d055cae6ad
-- title:
--   A nondegenerate label subspace is spanned by the first pairs of an ambient symplectic basis
-- statement:
--   Let $S\subseteq\mathbb F_2^n\oplus\mathbb F_2^n$ be a subspace of Pauli labels of dimension $2q\le 2n$ on which the commutation form $B$ of Eq. (16) is nondegenerate. Then there is a symplectic basis $e_1,\dots,e_n,f_1,\dots,f_n$ of the whole label space,
--   $$B(e_i,f_j)=\delta_{ij},\qquad B(e_i,e_j)=B(f_i,f_j)=0,$$
--   such that $S$ consists exactly of the combinations $\sum_i(a_ie_i+b_if_i)$ with $a_i=b_i=0$ for all $i>q$; that is, $S=\operatorname{span}\{e_1,f_1,\dots,e_q,f_q\}$.
--
--   This is the special case of Lemma 2 needed to map a nondegenerate retained subspace onto the labels of the first $q$ qubits.
-- source:
--   Cha–Lee, Distributed Quantum Certification with Clifford Encoders, STOC 2027 submission #226, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/226.pdf, Lemma 2 (symplectic bases extend to the ambient space)

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace CliffordCert.Optimal

theorem UB.label_symplectic_basis_extension {n q : ℕ} (hqn : q ≤ n)
    (S : Submodule F₂ (Label n)) (hS : LabelNondegenerate S)
    (hdim : Module.finrank F₂ S = 2 * q) :
    ∃ e f : Fin n → Label n,
      (∀ i j, commutation (e i) (f j) = if i = j then 1 else 0) ∧
      (∀ i j, commutation (e i) (e j) = 0) ∧
      (∀ i j, commutation (f i) (f j) = 0) ∧
      ∀ v : Label n, v ∈ S ↔ ∃ a b : Fin n → F₂,
        (∀ i : Fin n, q ≤ i.val → a i = 0 ∧ b i = 0) ∧
        v = ∑ i, (a i • e i + b i • f i) := by sorry
end CliffordCert.Optimal
