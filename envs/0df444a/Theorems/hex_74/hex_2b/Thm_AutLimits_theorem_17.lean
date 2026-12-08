-- Prove2me | Theorems.hex_74.hex_2b.Thm_AutLimits_theorem_17
-- name    : AutLimits.theorem_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:40:00.66826+00:00
-- url     : https://prove2.me/theorems/742bc4a7-3e1a-54d1-a355-589aba8c02d8
-- title:
--   Theorem 17 (p. 101) — Block lengths of stabilizer codes with D^{(t)}_k logical group via transversal diagonal gates
-- statement:
--   **Theorem 17** (arXiv:2609.19250v1, p. 101). For every ⟦n,k⟧ stabilizer code C and every Clifford hierarchy level 1 ≤ t ≤ k: if, in some logical basis, every element of D^{(t)}_k is realized, modulo logical Z-type Paulis (and global phase), as the logical action of a codespace-preserving tensor product ⊗_{j=1}^{n} U_j of arbitrary single-qubit diagonal unitaries U_j, then n ≥ Σ_{s=1}^{t} C(k,s). For every 1 ≤ t ≤ k there is such a code with n = Σ_{s=1}^{t} C(k,s) and d = 1 (Construction 3).
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: physical qubits [n] → an arbitrary finite type Q with n = |Q|; witnesses on Fin n; reason: relabelling qubits changes no instance
--   - encoding: "realized, modulo logical Z-type Paulis, by the logical action of a code-preserving tensor product of arbitrary physical diagonal single-qubit gates in some logical basis" → ∃ logical basis L and encoding isometry E fixed by L such that for each class g ∈ D^{(t)}_k there are diagonal single-qubit unitaries U_j with ⊗U_j preserving the codespace and (⊗U_j) E = c · E · Ū, Ū the normalized representative of an element of D̃^{(t)}_k in the class g; reason: the logical action of a code-preserving U is the k-qubit Ū with U E = E Ū up to phase; "modulo logical Z-type Paulis" is membership in the coset g
--   - reading: "Equality can be achieved at d = 1" → for every 1 ≤ t ≤ k a stabilizer code on Fin (Σ_{s=1}^{t} C(k,s)) with distance 1 satisfying the hypothesis; reason: Construction 3
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Theorem 17, p. 101

import Mathlib
import Definitions.hex_82.hex_7a.Def_AutLimits_Unitary

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Theorem 17** (block lengths of stabilizer codes with `D^{(t)}_k` logical group via transversal
diagonal gates; arXiv:2609.19250v1, p. 101). Let `C` be an `⟦n, k⟧` stabilizer code and fix a
Clifford hierarchy level `1 ≤ t ≤ k`. Suppose that, in some logical basis `L` of `C` (with an
encoding isometry `E` fixed by it), every element of `D^{(t)}_k` is realized, modulo logical Z-type
Paulis (and global phase), by the logical action of a code-preserving tensor product
`⊗_{j} U_j` of arbitrary physical diagonal single-qubit unitaries: `(⊗ U_j) E = c E Ū` with `Ū`
the normalized representative of an element of `D̃^{(t)}_k` in the given class of
`D^{(t)}_k = D̃^{(t)}_k / Z_k`. Then `n ≥ Σ_{s=1}^{t} C(k, s)` (D70). Equality can be achieved at
`d = 1` (for every `1 ≤ t ≤ k`). -/
theorem theorem_17 :
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (t : ℕ), 1 ≤ t → t ≤ k →
      ∀ C : SignedStabCode Q k,
      (∃ (L : LogicalBasis C.toStabilizerCode) (E : Matrix (Ket Q) (Ket (Fin k)) ℂ),
        IsEncoding (codespace C) L.vec E ∧
        ∀ g : Dquot t (Fin k), ∃ Uj : Q → Op1, (∀ j, Uj j ∈ unitary Op1 ∧ (Uj j).IsDiag) ∧
          PreservesSpace (codespace C) (tensorOp Uj) ∧
          ∃ φ : Dtilde t (Fin k), (QuotientGroup.mk φ : Dquot t (Fin k)) = g ∧
            ∃ c : ℂ, tensorOp Uj * E = c • (E * diagOp (φ : DiagPhase (Fin k)))) →
      ∑ s ∈ Finset.Icc 1 t, k.choose s ≤ Fintype.card Q) ∧
    ∀ k t : ℕ, 1 ≤ t → t ≤ k →
      ∃ C : SignedStabCode (Fin (∑ s ∈ Finset.Icc 1 t, k.choose s)) k,
        distance C.toStabilizerCode = 1 ∧
        ∃ (L : LogicalBasis C.toStabilizerCode) (E : Matrix (Ket (Fin (∑ s ∈ Finset.Icc 1 t, k.choose s))) (Ket (Fin k)) ℂ),
          IsEncoding (codespace C) L.vec E ∧
          ∀ g : Dquot t (Fin k), ∃ Uj : Fin (∑ s ∈ Finset.Icc 1 t, k.choose s) → Op1,
            (∀ j, Uj j ∈ unitary Op1 ∧ (Uj j).IsDiag) ∧
            PreservesSpace (codespace C) (tensorOp Uj) ∧
            ∃ φ : Dtilde t (Fin k), (QuotientGroup.mk φ : Dquot t (Fin k)) = g ∧
              ∃ c : ℂ, tensorOp Uj * E = c • (E * diagOp (φ : DiagPhase (Fin k))) := by sorry

end AutLimits
