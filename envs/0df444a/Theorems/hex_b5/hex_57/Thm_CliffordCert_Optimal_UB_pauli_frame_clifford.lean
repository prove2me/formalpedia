-- Prove2me | Theorems.hex_b5.hex_57.Thm_CliffordCert_Optimal_UB_pauli_frame_clifford
-- name    : CliffordCert.Optimal.UB.pauli_frame_clifford
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:42:19.632501+00:00
-- url     : https://prove2.me/theorems/b55743d4-2343-583c-9072-88470ef08e1c
-- title:
--   Every symplectic Pauli frame is the image of the standard frame under a unitary
-- statement:
--   Let $e_1,\dots,e_n,f_1,\dots,f_n\in\mathbb F_2^{2n}$ be a symplectic basis for the commutation form $B$ of Eq. (16): $B(e_i,f_j)=\delta_{ij}$ and $B(e_i,e_j)=B(f_i,f_j)=0$. Then there is a unitary $U$ on $n$ qubits such that for every $i$,
--   $$UP_{e_i}U^\dagger=\pm X_i,\qquad UP_{f_i}U^\dagger=\pm Z_i,$$
--   where $X_i$ and $Z_i$ are the Pauli $X$ and $Z$ matrices on qubit $i$ (the Pauli matrices with labels $(\mathbf e_i,0)$ and $(0,\mathbf e_i)$).
--
--   This is the realization step behind Lemma 4: a unitary can move any symplectic frame of Pauli operators to the standard one, so any nondegenerate subspace of labels can be moved onto the labels supported on the retained qubits.
-- source:
--   Cha–Lee, Distributed Quantum Certification with Clifford Encoders, STOC 2027 submission #226, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/226.pdf, Lemma 4 (via [DDM03]: Clifford unitaries realize symplectic maps)

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace CliffordCert.Optimal

theorem UB.pauli_frame_clifford {n : ℕ} (e f : Fin n → Label n)
    (hef : ∀ i j, commutation (e i) (f j) = if i = j then 1 else 0)
    (hee : ∀ i j, commutation (e i) (e j) = 0)
    (hff : ∀ i j, commutation (f i) (f j) = 0) :
    ∃ U : Mat (Bits n), U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ∀ i, (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
              U * pauli (e i) * Uᴴ = s • pauli ((Pi.single i 1, 0) : Label n)) ∧
           (∃ s : ℂ, (s = 1 ∨ s = -1) ∧
              U * pauli (f i) * Uᴴ = s • pauli ((0, Pi.single i 1) : Label n)) := by sorry
end CliffordCert.Optimal
