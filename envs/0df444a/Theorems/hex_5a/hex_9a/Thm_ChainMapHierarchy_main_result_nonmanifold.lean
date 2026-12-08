-- Prove2me | Theorems.hex_5a.hex_9a.Thm_ChainMapHierarchy_main_result_nonmanifold
-- name    : ChainMapHierarchy.main_result_nonmanifold
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:44:35.66042+00:00
-- url     : https://prove2.me/theorems/5a9a00c3-a883-5fab-a47e-d56a8685da51
-- title:
--   Main result: addressable Clifford gates in ALP and addressable CCZ gates in 3ALP (Eqs. (207)-(225))
-- statement:
--   **ALP** (two blocks; logical qubits $(b,(i,xy))$ and $(b,(i,z))$ with $i\in(\mathbb Z_{d_x}\setminus\{0_x\})\cup\mathbb Z_{d_y}$, Eqs. (199)-(200)). There is a depth $D$ such that for all $d_x,d_y,d_z\ge2$ and all basis labels $i,j$ each of the following logical gates is implemented by a circuit of $Z$, $CZ$, $S$, $S^\dagger$ gates of depth at most $D$. Whenever $i+1$ or $j+1$ appears, it must also be a basis label.
--   * Inter-block: $\overline{CZ}_{iz,jxy}\overline{CZ}_{(i+1)z,jxy}$ (207), $\overline{CZ}_{ixy,jxy}$ (209), $\overline{CZ}_{iz,jz}\overline{CZ}_{iz,(j+1)z}\overline{CZ}_{(i+1)z,jz}\overline{CZ}_{(i+1)z,(j+1)z}$ (210), $\overline{CZ}_{ixy,jz}\overline{CZ}_{ixy,(j+1)z}$ (211).
--   * Intra-block: $\overline{CZ}_{iz,jxy}\overline{CZ}_{(i+1)z,jxy}$ (212), $\overline{CZ}_{ixy,jxy}$ for $i\neq j$ (213), $\bar S_{ixy}$ (217), and $\bar S_{iz}\bar S_{(i+1)z}\overline{CZ}_{iz,(i+1)z}$ (218).
--
--   **3ALP** (three blocks; logical qubits $(b,(i,x|y|z))$ with $i\in(\mathbb Z_{d_x}\setminus\{0_x\})\cup\mathbb Z_{d_{\tilde x}}$, Eq. (220)). There is a depth $D$ such that for all $d_x,d_{\tilde x},d_y,d_z\ge2$ and basis labels the following are implemented by circuits of multi-controlled $Z$ gates on at most three qubits, of depth at most $D$:
--   * $\overline{CCZ}^{zxy}_{ijk}\overline{CCZ}^{zxy}_{(i+1)jk}\overline{CCZ}^{zxy}_{ij(k+1)}\overline{CCZ}^{zxy}_{(i+1)j(k+1)}$ (224);
--   * $\overline{CCZ}^{xxx}_{ijk}$ (225).
--
--   Differences from the source:
--   - encoding: the action of an operator on the code space (a logical gate) → equality on every logical computational basis state $|\bar s\rangle$ (the uniform superposition over a coset $\sum_\alpha s_\alpha\,\mathrm{xrep}_\alpha+\operatorname{im}d_0$, unnormalized), for every choice of logical basis; reason: these states span the code space; normalization and linear extension change nothing
--   - reading: "addressable Clifford and non-Clifford gates in families of fracton models" → the gates printed in Eqs. (207), (209)-(213), (217)-(218) for ALP and (224)-(225) for 3ALP; reason: these are the gates the paper constructs explicitly (Sections IV D-E); the CNOT and Hadamard remarks of pp. 45-46 give no explicit logical action
--   - reading: indices $i,j,k$ ranging over row/column labels → only basis labels, i.e. never the excluded column $0_x$; in gates that involve $i+1$ or $j+1$ (or $k+1$), these must also be basis labels; reason: the paper notes (p. 45) that for $i=0_x$ or $i+1=0_x$ the gate (207) becomes controlled on a parity of logicals in this basis
--   - reading: "constant depth" along the families → one depth bound $D$ for all sizes $d_x,d_y,d_z\ge2$ (resp. $d_x,d_{\tilde x},d_y,d_z\ge2$) and all labels; reason: for each fixed size every listed gate has a finite-depth circuit of the listed gate types
--   - reading: intra-block $\overline{CZ}$ and $\bar S$ "as circuits of CZ and $S^{(\dagger)}$"; $\overline{CCZ}$ "as CCZ" → gate sets $\{Z,CZ,S,S^\dagger\}$ and $\{Z,CZ,CCZ\}$; reason: the intra-block construction (Eq. (113)) produces $Z$ gates at collisions (p. 39)
--   - encoding: the dual (plane-like) logical basis of 3ALP, not printed → the dual basis $a^1_i\otimes l^0_y\otimes l_{z1}$, $a^0_i\otimes l^1_y\otimes l_{z1}$, $a^0_i\otimes l^0_y\otimes l_{z0}$ of Eq. (220); reason: the dual basis of a homology basis is unique up to coboundaries
--   - encoding: "two code blocks" of ALP and three of 3ALP → blocks indexed by $\{0,1\}$ and $\{0,1,2\}$; reason: the gates act on these blocks
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, abstract and Section I A, p. 3; Sections IV D-E, pp. 42-47

import Mathlib
import Definitions.hex_62.hex_ec.Def_ChainMapHierarchy_ToricCodes

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Main result: addressable gates in non-manifold fracton codes** (Sections IV D-E),
arXiv:2609.02999v1, p. 3; the gates of Eqs. (207), (209)-(213), (217)-(218), (224)-(225).

ALP (two blocks `0, 1`; logical qubits `(b, (i, xy))`, `(b, (i, z))` with
`i ∈ (Z_dx ∖ {0_x}) ∪ Z_dy`, Eqs. (199)-(200)): there is a depth `D` such that for all
`dx, dy, dz ≥ 2` and all basis labels `i, j` (and, in the gates that involve them, `i+1` and `j+1` also basis
labels), each of the following logical gates is implemented by a circuit of `Z`, `CZ`,
`S`, `S†` gates of depth `≤ D`: the inter-block `CZ̄_{iz,jxy} CZ̄_{(i+1)z,jxy}` (207),
`CZ̄_{ixy,jxy}` (209), `CZ̄_{iz,jz} CZ̄_{iz,(j+1)z} CZ̄_{(i+1)z,jz} CZ̄_{(i+1)z,(j+1)z}` (210),
`CZ̄_{ixy,jz} CZ̄_{ixy,(j+1)z}` (211); the intra-block `CZ̄_{iz,jxy} CZ̄_{(i+1)z,jxy}` (212) and
`CZ̄_{ixy,jxy}` for `i ≠ j` (213); `S̄_{ixy}` (217) and `S̄_{iz} S̄_{(i+1)z} CZ̄_{iz,(i+1)z}` (218).

3ALP (three blocks; logical qubits `(b, (i, x|y|z))`, `i ∈ (Z_dx ∖ {0_x}) ∪ Z_dx̃`, Eq. (220)):
there is a depth `D` such that for all `dx, dx̃, dy, dz ≥ 2` and admissible labels, the logical
`CCZ̄^{zxy}_{ijk} CCZ̄^{zxy}_{(i+1)jk} CCZ̄^{zxy}_{ij(k+1)} CCZ̄^{zxy}_{(i+1)j(k+1)}` (224) and
`CCZ̄^{xxx}_{ijk}` (225) are implemented by circuits of multi-controlled `Z` gates on at most
three qubits of depth `≤ D`. -/
theorem main_result_nonmanifold :
    (∃ D : ℕ, ∀ dx dy dz : ℕ, 2 ≤ dx → 2 ≤ dy → 2 ≤ dz →
      ∀ (i j : PIRaw dx dy) (hi : Admissible i) (hj : Admissible j),
        let G := fun g : Gate (Fin 2 × (alp dx dy dz).Qubit) =>
          IsZGate g ∨ IsCZGate g ∨ IsSGate g ∨ IsSdagGate g
        let A := blockLogState (alp dx dy dz) (alpXrep dx dy dz) 2
        let qz : Fin 2 → (r : PIRaw dx dy) → Admissible r → Fin 2 × (PIIdx dx dy × Fin 2) :=
          fun b r h => (b, (toIdx r h, 1))
        let qxy : Fin 2 → (r : PIRaw dx dy) → Admissible r → Fin 2 × (PIIdx dx dy × Fin 2) :=
          fun b r h => (b, (toIdx r h, 0))
        -- (207)
        (∀ hi' : Admissible (rawSucc i), ∃ U, HasDepthAtMost G D U ∧ Implements A U
          (czOp (qz 0 i hi) (qxy 1 j hj) * czOp (qz 0 (rawSucc i) hi') (qxy 1 j hj))) ∧
        -- (209)
        (∃ U, HasDepthAtMost G D U ∧ Implements A U (czOp (qxy 0 i hi) (qxy 1 j hj))) ∧
        -- (210)
        (∀ (hi' : Admissible (rawSucc i)) (hj' : Admissible (rawSucc j)),
          ∃ U, HasDepthAtMost G D U ∧ Implements A U
            (czOp (qz 0 i hi) (qz 1 j hj) * czOp (qz 0 i hi) (qz 1 (rawSucc j) hj') *
              czOp (qz 0 (rawSucc i) hi') (qz 1 j hj) *
              czOp (qz 0 (rawSucc i) hi') (qz 1 (rawSucc j) hj'))) ∧
        -- (211)
        (∀ hj' : Admissible (rawSucc j), ∃ U, HasDepthAtMost G D U ∧ Implements A U
          (czOp (qxy 0 i hi) (qz 1 j hj) * czOp (qxy 0 i hi) (qz 1 (rawSucc j) hj'))) ∧
        -- (212)
        (∀ hi' : Admissible (rawSucc i), ∃ U, HasDepthAtMost G D U ∧ Implements A U
          (czOp (qz 0 i hi) (qxy 0 j hj) * czOp (qz 0 (rawSucc i) hi') (qxy 0 j hj))) ∧
        -- (213)
        (i ≠ j → ∃ U, HasDepthAtMost G D U ∧ Implements A U (czOp (qxy 0 i hi) (qxy 0 j hj))) ∧
        -- (217)
        (∃ U, HasDepthAtMost G D U ∧ Implements A U (sOp (qxy 0 i hi))) ∧
        -- (218)
        (∀ hi' : Admissible (rawSucc i), ∃ U, HasDepthAtMost G D U ∧ Implements A U
          (sOp (qz 0 i hi) * sOp (qz 0 (rawSucc i) hi') *
            czOp (qz 0 i hi) (qz 0 (rawSucc i) hi')))) ∧
    (∃ D : ℕ, ∀ dx dx' dy dz : ℕ, 2 ≤ dx → 2 ≤ dx' → 2 ≤ dy → 2 ≤ dz →
      ∀ (i j k : PIRaw dx dx') (hi : Admissible i) (hj : Admissible j) (hk : Admissible k),
        let A := blockLogState (alp3 dx dx' dy dz) (alp3Xrep dx dx' dy dz) 3
        let q : Fin 3 → (r : PIRaw dx dx') → Admissible r → Fin 3 → Fin 3 × (PIIdx dx dx' × Fin 3) :=
          fun b r h t => (b, (toIdx r h, t))
        -- (224)
        (∀ (hi' : Admissible (rawSucc i)) (hk' : Admissible (rawSucc k)),
          ∃ U : Op (Fin 3 × (alp3 dx dx' dy dz).Qubit), HasDepthAtMost (IsMCZGateUpTo 3) D U ∧
            Implements A U
              (mczOp {q 0 i hi 2, q 1 j hj 0, q 2 k hk 1} *
                mczOp {q 0 (rawSucc i) hi' 2, q 1 j hj 0, q 2 k hk 1} *
                mczOp {q 0 i hi 2, q 1 j hj 0, q 2 (rawSucc k) hk' 1} *
                mczOp {q 0 (rawSucc i) hi' 2, q 1 j hj 0, q 2 (rawSucc k) hk' 1})) ∧
        -- (225)
        (∃ U : Op (Fin 3 × (alp3 dx dx' dy dz).Qubit), HasDepthAtMost (IsMCZGateUpTo 3) D U ∧
          Implements A U (mczOp {q 0 i hi 0, q 1 j hj 0, q 2 k hk 0}))) := by sorry

end ChainMapHierarchy
