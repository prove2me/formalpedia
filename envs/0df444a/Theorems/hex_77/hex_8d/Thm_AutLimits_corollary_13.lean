-- Prove2me | Theorems.hex_77.hex_8d.Thm_AutLimits_corollary_13
-- name    : AutLimits.corollary_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:48.881488+00:00
-- url     : https://prove2.me/theorems/778de76b-45bd-5b1f-86a2-6e3617e76ea0
-- title:
--   Corollary 13 (p. 94) — Complete-hypergraph CSS codes at the third Clifford hierarchy level
-- statement:
--   **Corollary 13** (arXiv:2609.19250v1, p. 94). For every k ≥ 3, the code C of Construction 3 with t = 3 (qubits on all singletons, pairs and triples of [k], Z-type edge stabilizers Z_{ij}Z_iZ_j and triangle stabilizers Z_{ijl}Z_{jl}Z_i) is a ⟦k(k²+5)/6, k, (dx = k(k−1)/2 + 1, dz = 1)⟧ CSS code on which every element of D^{(3)}_k = ⟨T_k, CS_k, CCZ_k⟩ is the logical action of a tensor product of powers of physical T gates: logical T_i by T_{i}, logical CS_ij by T_{i}T_{j}T†_{ij}, logical CCZ_ijl by T_{i}T_{j}T_{l}T†_{ij}T†_{il}T†_{jl}T_{ijl}.
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: CSS code C = C_x ⊕ C_z; CSS logical basis (L_x, L_z) → CSSCode (a StabilizerCode with C = {(x | z) : x ∈ C_x, z ∈ C_z}); IsCSSBasis L (X̄_i pure X, Z̄_i pure Z); reason: Definitions 34-36; same objects
--   - encoding: qubits labelled by singletons, pairs and triples → qubit type HEdge k 3; reason: Construction 3
--   - reading: the code C (codespace) → the all-plus CSS code (cssCodespace) with encoding (D38) and basis (D39); reason: Construction 3 defines the stabilizers without signs and gives the encoded basis (D38)
--   - generalization: "D^{(3)}_k = ⟨T_k, CS_k, CCZ_k⟩ is transversal on C" → every element of D̃^{(3)}_k (normalized representative) is, up to global phase, the logical action (through the encoding (D38)) of a tensor product of powers of T; reason: realizing every element of D̃^{(3)}_k realizes every class of D^{(3)}_k = D̃/Z_k; the construction (Eqs. (D43)-(D44)) gives exactly this
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Corollary 13, p. 94

import Mathlib
import Definitions.hex_28.hex_1b.Def_AutLimits_Constructions

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Corollary 13** (complete-hypergraph CSS codes at the third Clifford hierarchy level;
arXiv:2609.19250v1, p. 94). Take `t = 3` and `k ≥ 3` in Construction 3. The code `C` (qubits on
all singletons, pairs and triples of `[k]`, Z-type parity stabilizers, no X-stabilizers) is a
`⟦k(k² + 5)/6, k, (d_x = k(k-1)/2 + 1, d_z = 1)⟧` CSS code, `E` of Eq. (D38) is an encoding fixed
by the logical basis (D39), and every element of `D̃^{(3)}_k` (hence of
`D^{(3)}_k = ⟨T_k, CS_k, CCZ_k⟩`) is, up to global phase, the logical action of a tensor product of
powers of physical `T = Z^{(3)}` gates; explicitly logical `T_i` is implemented by `T_{{i}}`,
logical `CS_{ij}` by `T_{{i}} T_{{j}} T†_{{i,j}}` and logical `CCZ_{ijl}` by
`T_{{i}} T_{{j}} T_{{l}} T†_{{i,j}} T†_{{i,l}} T†_{{j,l}} T_{{i,j,l}}`. -/
theorem corollary_13 (k : ℕ) (hk : 3 ≤ k) :
    Fintype.card (HEdge k 3) = k * (k ^ 2 + 5) / 6 ∧
    ∃ C : CSSCode (HEdge k 3) k, C.cx = ⊥ ∧ C.cz = c3Cz k 3 ∧
      distX C = k * (k - 1) / 2 + 1 ∧ distZ C = 1 ∧
      (∃ L : LogicalBasis C.toStabilizerCode, L.vec = c3Basis k 3) ∧
      IsEncoding (cssCodespace C) (c3Basis k 3) (c3Enc k 3) ∧
      (∀ φ ∈ Dtilde 3 (Fin k), ∃ e : HEdge k 3 → ℕ,
        PreservesSpace (cssCodespace C) (tensorOp fun A => Zt 3 ^ e A) ∧
        ∃ c : ℂ, (tensorOp fun A => Zt 3 ^ e A) * c3Enc k 3 = c • (c3Enc k 3 * diagOp φ)) ∧
      (∀ i : Fin k, ∃ c : ℂ,
        (tensorOp fun A : HEdge k 3 => if A.1 = {i} then Zt 3 else 1) * c3Enc k 3 =
          c • (c3Enc k 3 * onQubitOp i (Zt 3))) ∧
      (∀ i j : Fin k, i ≠ j → ∃ c : ℂ,
        (tensorOp fun A : HEdge k 3 => if A.1 = {i} ∨ A.1 = {j} then Zt 3
          else if A.1 = {i, j} then star (Zt 3) else 1) * c3Enc k 3 =
          c • (c3Enc k 3 * Matrix.diagonal fun x => Complex.I ^ (x i * x j).val)) ∧
      (∀ i j l : Fin k, i ≠ j → i ≠ l → j ≠ l → ∃ c : ℂ,
        (tensorOp fun A : HEdge k 3 => if A.1 = {i} ∨ A.1 = {j} ∨ A.1 = {l} ∨ A.1 = {i, j, l}
          then Zt 3 else if A.1 = {i, j} ∨ A.1 = {i, l} ∨ A.1 = {j, l} then star (Zt 3) else 1) *
            c3Enc k 3 =
          c • (c3Enc k 3 * Matrix.diagonal fun x => (-1 : ℂ) ^ (x i * x j * x l).val)) := by sorry

end AutLimits
