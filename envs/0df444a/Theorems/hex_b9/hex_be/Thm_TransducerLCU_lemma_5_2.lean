-- Prove2me | Theorems.hex_b9.hex_be.Thm_TransducerLCU_lemma_5_2
-- name    : TransducerLCU.lemma_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:37.1705+00:00
-- url     : https://prove2.me/theorems/b9be79e9-6397-506c-a9de-633425264863
-- title:
--   Lemma 5.2 (magnitude decomposition) — $\lambda=O(\sqrt d\|A\|_{1\to2})$, bounds on $\bar C$ and $C_{\max}$, $\|\tilde A-A\|=O(\epsilon)$
-- statement:
--   There is a universal constant $C>0$ with the following property. Take $N$, $d\ge1$, a $b$-bit entry encoding, values $M>0$, $R>0$ (the known $\|A\|_{\max}$, $\|A\|_{1\to2}$) and $0<\epsilon<1$. Let $m$ be the smallest index with $\mu_m=2^mR/\sqrt d\ge M$ (Eqs. (198)-(199)). There are numbers $\alpha_0,\dots,\alpha_m>0$ and oracle circuits $U_0,\dots,U_m$ in the sparse oracles $(O_F,O_A)$, built from these public data only, with query counts $C_j$, such that
--   $$\lambda=\sum_j\alpha_j\le C\sqrt dR\ (202),\quad\bar C=\frac{\sum_j\alpha_jC_j}\lambda\le C\,\ell(\sqrt dM/R)\,\ell(dR/\epsilon)\ (203),\quad C_{\max}=\max_jC_j\le C\,\frac{\sqrt dM}R\,\ell(dR/\epsilon)\ (204),$$
--   where $\ell(x)=\max\{1,\log x\}$. Moreover, take any Hermitian $A\in\mathbb C^{N\times N}$ with $\|A\|_{\max}=M$ and $\|A\|_{1\to2}=R$, and any sparse access $(O_F,O_A)$ of $A$ (which makes $A$ $d$-sparse). Then each $U_j$ is a block-encoding of $\tilde A_j/\alpha_j$ for some $\tilde A_j$, with $\|\sum_j\tilde A_j-A\|\le C\epsilon$ (205).
--
--   Differences from the source:
--   - reading: O(·) / Θ(·) and 'error ≤ O(ϵ)' → one universal constant C > 0 (resp. 0 < c₁, C) fixed before every parameter, oracle and dimension; the error bound uses the same C; reason: standard meaning of the paper's asymptotic statements; the constant is uniform over all instances (planning reading R1)
--   - reading: log x in the query/degree bound → ℓ(x) = max{1, log x} (natural log); reason: the printed logarithms vanish or are negative at admitted boundary values (d = 1, ϵ ≥ 1, T < ϵ, p = 1, √d‖A‖_max = ‖A‖_{1→2}), where the literal bound would allow ≤ 0 queries; the base only changes C (reading R2)
--   - reading: 'we can implement / construct', 'there exists a quantum algorithm', 'the algorithm of Section 4.2' → ∃ an oracle circuit (OracleCircuit term) built from the public data named in the statement, quantified before the hidden oracles, that works for every hidden instance meeting the promises; reason: a circuit chosen after the hidden data could hard-code the answer with 0 queries (reading R4)
--   - reading: 'a block-encoding of A′/α' → IsBlockEncodingAt … α 0 A′, i.e. A′ = α · (⟨0|⊗I)U(|0⟩⊗I); reason: Definition 2.2 with error 0 for A′; the approximation is carried by ‖A′ − A‖ (reading R6)
--   - encoding: sparse oracles O_F|i,ℓ⟩ = |i,f(i,ℓ)⟩ (ℓ ∈ [d]), O_A|i,k,z⟩ = |i,k,z ⊕ A_ik⟩ (z ∈ {0,1}^b) → SparseAccess: ℓ ranges over Fin N and ℓ ↦ f(i,ℓ) is a permutation whose first d values cover every non-zero of row i (padding with zero entries); entries are exact in a public b-bit decoding dec; the bound is uniform in N, b and dec; O_F, O_A, adjoints and controlled versions each count one query; reason: makes O_F a unitary permutation; such data exist exactly when every row has at most d non-zeros (reading R7)
--   - encoding: ‖A‖_max, ‖A‖_{1→2} (A ≠ 0 implicit) → values M > 0, R > 0 with maxNorm A = M and norm12 A = R; reason: the bounds divide by ‖A‖_{1→2} and µ_0 = ‖A‖_{1→2}/√d; A = 0 only gives undefined expressions
--   - reading: known ‖A‖_max and ‖A‖_{1→2} → public inputs M, R that the circuit may depend on; instances satisfy maxNorm A = M, norm12 A = R exactly; reason: 'known' means the circuit receives the value (reading R4)
--   - encoding: A = Σ_{j=0}^m A_j with the pieces (200)-(201) → m + 1 circuits and normalizations indexed by Fin (magIndex d M R + 1); reason: the pieces enter the statement only through their number m + 1 and the target A = Σ_j A_j of (205); m is computed from M, R, d as in (199)
-- source:
--   arXiv:2609.40073v1, Lemma 5.2, p. 33

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_e3.hex_8f.Def_TransducerLCU_SparseAccess

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Lemma 5.2** (arXiv:2609.40073v1, p. 33; decomposition Eqs. (198)–(201), p. 32). There is a
universal constant `C > 0` such that for all `N`, `d ≥ 1`, every `b`-bit entry encoding `dec`, all
values `M > 0`, `R > 0` (the known `‖A‖_max`, `‖A‖_{1→2}`) and every `0 < ϵ < 1`: with `m` the smallest
index such that `µ_m = 2^m R/√d ≥ M` (Eqs. (198)–(199)), there are numbers `α_0, …, α_m > 0` and
oracle circuits `U_0, …, U_m` in the sparse oracles `(O_F, O_A)`, built from these public data only,
with query counts `C_j`, such that
  `λ = Σ_j α_j ≤ C √d R`   (202),
  `C̄ = Σ_j α_j C_j / λ ≤ C ℓ(√d M/R) ℓ(d R/ϵ)`   (203),
  `C_max = max_j C_j ≤ C (√d M/R) ℓ(d R/ϵ)`   (204)
(`ℓ(x) = max {1, log x}`), and for every Hermitian `A ∈ ℂ^{N×N}` with `‖A‖_max = M`, `‖A‖_{1→2} = R`
and every sparse access `(O_F, O_A)` of `A` (which makes `A` `d`-sparse), each `U_j` is a
block-encoding of `Ã_j/α_j` for some `Ã_j` with `‖Σ_j Ã_j − A‖ ≤ C ϵ`   (205). -/
theorem lemma_5_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N d b : ℕ) (dec : (Fin b → Bool) → ℂ) (M R ε : ℝ),
        1 ≤ d → 0 < M → 0 < R → 0 < ε → ε < 1 →
        ∃ (α : Fin (magIndex d M R + 1) → ℝ)
          (U : Fin (magIndex d M R + 1) → OracleCircuit SparseOracle (SparseOracle.space N b) (Fin N)),
          (∀ j, 0 < α j) ∧
          ∑ j, α j ≤ C * Real.sqrt d * R ∧
          (∑ j, α j * (U j).queryCount) / (∑ j, α j) ≤
            C * ell (Real.sqrt d * M / R) * ell (d * R / ε) ∧
          (∀ j, ((U j).queryCount : ℝ) ≤ C * (Real.sqrt d * M / R) * ell (d * R / ε)) ∧
          ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian → maxNorm A = M → norm12 A = R →
            ∀ acc : SparseAccess N d b dec A,
              ∃ At : Fin (magIndex d M R + 1) → Matrix (Fin N) (Fin N) ℂ,
                (∀ j, (U j).IsBlockEncodingAt (sparseOracles acc) (α j) 0 (At j)) ∧
                ‖∑ j, At j - A‖ ≤ C * ε := by sorry

end TransducerLCU
