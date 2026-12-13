-- Prove2me | Theorems.hex_ca.hex_e4.Thm_TransducerLCU_theorem_4_1
-- name    : TransducerLCU.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:35.482483+00:00
-- url     : https://prove2.me/theorems/cae4a02c-1e2d-5b52-9fcf-4b37659779a0
-- title:
--   Theorem 4.1 (Cayley transformation of LCU; corrected: $\max_jC_j\ge1$) — $S$ of Eq. (122) transduces $\mathrm{Cay}(Y)$, $w(S)\le1+2\sum q_jC_j$, $K(S)\le6\max C_j$, $O(1)$ queries
-- statement:
--   Let $V_j=G_j^{[C_j]}Q_j^{[C_j]}\cdots Q_j^{[1]}G_j^{[0]}$ ($j$ in a finite index set with distinguished $0$) be circuits of Assumption 2.1 on signal $\otimes$ system with $C_j$ oracle slots, at least one of them making an oracle call ($\max_jC_j\ge1$). Let $q_j\ge0$ with $\sum_jq_j=1$, and let $U_p$ be a unitary on the index register with $U_p|0\rangle=\sum_j\sqrt{q_j}|j\rangle$. Let $S=\Phi\,\mathcal U_p^\dagger S_V\mathcal U_p$ be the circuit of Eqs. (122)-(124), built from the Lemma 3.1 clock transducers $S_{V_j}$ of Eq. (33) (for $C_j=0$, Eq. (33) reads $S_{V_j}=G_j^{[0]}$ with an empty private space). Its public space is "index, signal and clock registers all $0$". Then:
--   * $S=W_1(I\oplus\mathrm{Sel}_Q)W_0$ for unitaries $W_0,W_1$ that do not depend on the primitive oracles. This is one call to the coherent select of Assumption 2.1, i.e. $O(1)$ primitive queries.
--   * Take any instance of the primitive oracles (unitaries) for which each $V_j$ is a Hermitian block-encoding of $H_j$, and put $Y=\sum_jq_jH_j$. Then $S$ is a transducer of $\mathrm{Cay}(Y)=(I-iY)(I+iY)^{-1}$ with a catalyst map $\Gamma$ such that
--   $$\Gamma^\dagger\Gamma=2\Big(1+\sum_jq_jC_j\Big)(I+Y^2)^{-1}-I\quad(126),\qquad w(S)=\|\Gamma\|^2\le1+2\sum_jq_jC_j,$$
--   $I-T$ is invertible and $K(S)\le6\max_jC_j$ (127).
--
--   Differences from the source:
--   - correction: V_j satisfies Assumption 2.1 with C_j oracle queries (any C_j ≥ 0) → hypothesis 1 ≤ max_j C_j (D.Cmax); reason: if every C_j = 0 then max C_j = 0, but K(S) ≥ 1/2 > 0 (‖T‖ ≤ 1, private space nonempty), so K(S) ≤ 6 max C_j fails (DISPROOF.md); the last step 1 + 2√C + 2C ≤ 6C of Eq. (180) needs C = max C_j ≥ 1. Excluded cases: only the families in which every V_j is oracle-free (planning correction R10, narrowed in moderation from C_j ≥ 1 for every j)
--   - reading: S_{V_j} = [0, E_{V_j}; B_{V_j}, T_{V_j}] from Lemma 3.1 (needs an oracle call) → for C_j = 0, Eq. (33) with L = 0, i.e. S_{V_j} = G_j^[0] with an empty private space (clockD = G_0); reason: Eq. (33) at L = 0 is |0⟩⟨0| ⊗ G_0 O_{−1} = G_0 (O_{−1} = I); Theorem 4.2's Step 1 (p. 30) itself uses an oracle-free V_J; checked numerically that (126), (127) and the transducer property hold with this convention
--   - reading: 'using O(1) queries to the primitive oracles' → S = W₁ (I ⊕ Sel_Q) W₀ with unitaries W₀, W₁ independent of the primitive oracles (quantified before them); reason: the proof (p. 26) implements S with one call of the parallel clock transducers, i.e. one call of Sel_Q, which costs O(1) primitive queries by Assumption 2.1 (reading R8)
--   - encoding: the circuit S of Eq. (122) with public space 'all ancilla registers zero' → cayleySplit: Eq. (122) on (index × signal × system) ⊕ (Σ_j Fin C_j × signal × system), relabelled as public = system (index i0, signal sig0, clock 0) ⊕ private = the rest; reason: clock registers of different lengths are a direct sum instead of being padded to max C_j; no block of S changes
--   - encoding: V_j a Hermitian block-encoding of H_j satisfying Assumption 2.1 → V_j = U_j(P) from public circuit data with unitary primitives P on the common signal ⊗ system register, IsHermitianBlockEncoding (U_j(P)) sig0 (H_j); reason: a primitive on a sub-register is P ⊗ I; Hermitian block-encoding means Hermitian unitary with block exactly H_j (Section 2.1)
--   - encoding: U_p |0⟩ = Σ_j √q_j |j⟩ → U_p unitary with column i0 equal to (√q_j)_j; reason: same condition; i0 is the index register's |0⟩
--   - encoding: finite-dimensional Hilbert spaces / qubit registers, operators, spectral norm → coordinate spaces over finite index types (any dimension), complex matrices, the L2 operator norm (Matrix.Norms.L2Operator); reason: Lean convention; same instances (s qubits is the index type Fin (2^s))
-- source:
--   arXiv:2609.40073v1, Theorem 4.1, p. 26

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Theorem 4.1** (Cayley transformation of LCU; arXiv:2609.40073v1, p. 26), corrected to
`max_j C_j ≥ 1`. Let `V_j = G_j^[C_j] Q_j^[C_j] ⋯ Q_j^[1] G_j^[0]` (`j` in a finite index set with
distinguished `0`) be circuits of Assumption 2.1 on `signal ⊗ system`, with `C_j` oracle slots, at
least one of them making an oracle call (`max_j C_j ≥ 1`), let `q_j ≥ 0` with `Σ_j q_j = 1`, and let `U_p` be a unitary on the index register with
`U_p |0⟩ = Σ_j √q_j |j⟩`. Let `S = Φ 𝒰_p† S_V 𝒰_p` be the circuit of Eqs. (122)–(124) built from the
Lemma 3.1 clock transducers `S_{V_j}` of Eq. (33) (for `C_j = 0`, Eq. (33) is `S_{V_j} = G_j^[0]` with
an empty private space), with public space "index, signal and clock registers all `0`".
Then:
* `S = W_1 (I ⊕ Sel_Q) W_0` for unitaries `W_0, W_1` that do not depend on the primitive oracles
  (one call to the coherent select of Assumption 2.1, i.e. `O(1)` primitive queries);
* for every instance of the primitive oracles (unitaries) for which each `V_j` is a Hermitian
  block-encoding of `H_j`, with `Y = Σ_j q_j H_j`: `S` is a transducer of `Cay(Y) = (I − iY)(I + iY)⁻¹`
  with a catalyst map `Γ` such that `Γ†Γ = 2(1 + Σ_j q_j C_j)(I + Y²)⁻¹ − I` (126),
  `w(S) = ‖Γ‖² ≤ 1 + 2 Σ_j q_j C_j`, `I − T` is invertible and `K(S) ≤ 6 max_j C_j` (127). -/
theorem theorem_4_1 {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig]
    [DecidableEq Sig] [Fintype Ix] [DecidableEq Ix] (i0 : Ix) (sig0 : Sig) {r : ℕ}
    (D : SharedCircuits (Sig × Sys) Ix r) (hC : 1 ≤ D.Cmax)
    (q : Ix → ℝ) (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (Up : Matrix Ix Ix ℂ) (hUp : Up ∈ Matrix.unitaryGroup Ix ℂ)
    (hUp0 : ∀ j, Up j i0 = (Real.sqrt (q j) : ℂ)) :
    (∃ W₀ W₁ : Matrix ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys)))
        ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys))) ℂ,
      W₀ ∈ Matrix.unitaryGroup _ ℂ ∧ W₁ ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        cayleyS D i0 sig0 Up P = W₁ * Matrix.fromBlocks 1 0 0 (D.selQ P) * W₀) ∧
    ∀ (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) (Hm : Ix → Matrix Sys Sys ℂ),
      (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
      (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (Hm j)) →
      let Y : Matrix Sys Sys ℂ := ∑ j, (q j : ℂ) • Hm j
      let S := cayleySplit D i0 sig0 Up P
      ∃ Γ, IsTransducer S (cayley Y) Γ ∧
        Γᴴ * Γ = ((2 * (1 + ∑ j, q j * D.C j) : ℝ) : ℂ) • (1 + Y * Y)⁻¹ - 1 ∧
        wComplexity Γ ≤ 1 + 2 * ∑ j, q j * D.C j ∧
        IsUnit (1 - tBlock S) ∧
        resolventNorm S ≤ 6 * D.Cmax := by sorry

end TransducerLCU
