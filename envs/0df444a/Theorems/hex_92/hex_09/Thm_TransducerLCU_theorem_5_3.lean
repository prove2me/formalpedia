-- Prove2me | Theorems.hex_92.hex_09.Thm_TransducerLCU_theorem_5_3
-- name    : TransducerLCU.theorem_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:34.566171+00:00
-- url     : https://prove2.me/theorems/9209bc67-2d5b-5a9a-b1d3-34babdbf1eeb
-- title:
--   Theorem 5.3 (sparse block-encoding via transducer-based LCU) — block-encoding of $A'/\alpha$ with $\alpha=\Theta(a)$, $\|A'-A\|\le O(\epsilon)$, given $a$, $\|A\|_{\max}$, $\|A\|_{1\to2}$
-- statement:
--   There are universal constants $c_1>0$, $C>0$ and $c_0>0$ with the following property. Take $N$, $d\ge1$, a $b$-bit entry encoding, $a>0$, $M>0$, $R>0$ (the known bound $a\ge\|A\|$ and the known $\|A\|_{\max}$, $\|A\|_{1\to2}$) and $0<\epsilon\le c_0a$. There are an oracle circuit in the sparse oracles $(O_F,O_A)$, built from these public data only, and a number $\alpha$ with $c_1a\le\alpha\le Ca$. The circuit makes at most
--   $$C\Big(\frac{\sqrt dM}R+\frac{\sqrt dR}a\,\ell\Big(\frac{\sqrt dM}R\Big)\ell\Big(\frac a\epsilon\Big)\Big)\ell\Big(\frac{dR}\epsilon\Big)\ell\Big(\frac a\epsilon\Big)$$
--   sparse-oracle calls, where $\ell(x)=\max\{1,\log x\}$. Take any Hermitian $A\in\mathbb C^{N\times N}$ with $\|A\|\le a$, $\|A\|_{\max}=M$, $\|A\|_{1\to2}=R$, and any sparse access $(O_F,O_A)$ of $A$ (which makes $A$ $d$-sparse). Then the circuit is a block-encoding of $A'/\alpha$ for some $A'$ with $\|A'-A\|\le C\epsilon$.
--
--   Differences from the source:
--   - reading: O(·) / Θ(·) and 'error ≤ O(ϵ)' → one universal constant C > 0 (resp. 0 < c₁, C) fixed before every parameter, oracle and dimension; the error bound uses the same C; reason: standard meaning of the paper's asymptotic statements; the constant is uniform over all instances (planning reading R1)
--   - reading: log x in the query/degree bound → ℓ(x) = max{1, log x} (natural log); reason: the printed logarithms vanish or are negative at admitted boundary values (d = 1, ϵ ≥ 1, T < ϵ, p = 1, √d‖A‖_max = ‖A‖_{1→2}), where the literal bound would allow ≤ 0 queries; the base only changes C (reading R2)
--   - reading: for any 0 < ϵ ≤ O(a) → ∃ universal c₀ > 0, ∀ ϵ with 0 < ϵ ≤ c₀ a; reason: standard meaning of an O-bound on the admissible range (reading R3)
--   - reading: 'we can implement / construct', 'there exists a quantum algorithm', 'the algorithm of Section 4.2' → ∃ an oracle circuit (OracleCircuit term) built from the public data named in the statement, quantified before the hidden oracles, that works for every hidden instance meeting the promises; reason: a circuit chosen after the hidden data could hard-code the answer with 0 queries (reading R4)
--   - reading: 'a block-encoding of A′/α' → IsBlockEncodingAt … α 0 A′, i.e. A′ = α · (⟨0|⊗I)U(|0⟩⊗I); reason: Definition 2.2 with error 0 for A′; the approximation is carried by ‖A′ − A‖ (reading R6)
--   - encoding: sparse oracles O_F|i,ℓ⟩ = |i,f(i,ℓ)⟩ (ℓ ∈ [d]), O_A|i,k,z⟩ = |i,k,z ⊕ A_ik⟩ (z ∈ {0,1}^b) → SparseAccess: ℓ ranges over Fin N and ℓ ↦ f(i,ℓ) is a permutation whose first d values cover every non-zero of row i (padding with zero entries); entries are exact in a public b-bit decoding dec; the bound is uniform in N, b and dec; O_F, O_A, adjoints and controlled versions each count one query; reason: makes O_F a unitary permutation; such data exist exactly when every row has at most d non-zeros (reading R7)
--   - encoding: ‖A‖_max, ‖A‖_{1→2} (A ≠ 0 implicit) → values M > 0, R > 0 with maxNorm A = M and norm12 A = R; reason: the bounds divide by ‖A‖_{1→2} and µ_0 = ‖A‖_{1→2}/√d; A = 0 only gives undefined expressions
--   - reading: known upper bound a ≥ ‖A‖ and known ‖A‖_max, ‖A‖_{1→2} → public inputs a, M, R; instances satisfy ‖A‖ ≤ a, maxNorm A = M, norm12 A = R; reason: 'known' means the circuit receives the value (reading R4)
--   - reading: 'queries to the sparse oracle assess to A' → calls to the sparse-access oracles (O_F, O_A); reason: typo 'assess' for 'access'
-- source:
--   arXiv:2609.40073v1, Theorem 5.3, p. 34

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_e3.hex_8f.Def_TransducerLCU_SparseAccess

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Theorem 5.3** (Sparse block-encoding via transducer-based LCU; arXiv:2609.40073v1, p. 34).
There are universal constants `c_1 > 0`, `C > 0` and `c_0 > 0` such that for all `N`, `d ≥ 1`, every
`b`-bit entry encoding `dec`, every `a > 0`, `M > 0`, `R > 0` (the known bound `a ≥ ‖A‖` and the known
`‖A‖_max`, `‖A‖_{1→2}`) and every `0 < ϵ ≤ c_0 a`, there are an oracle circuit in the sparse oracles
`(O_F, O_A)`, built from these public data only, and a number `α` with `c_1 a ≤ α ≤ C a`, the circuit
making at most
  `C (√d M/R + (√d R/a) ℓ(√d M/R) ℓ(a/ϵ)) ℓ(d R/ϵ) ℓ(a/ϵ)`
sparse-oracle calls (`ℓ(x) = max {1, log x}`), such that for every Hermitian `A ∈ ℂ^{N×N}` with
`‖A‖ ≤ a`, `‖A‖_max = M`, `‖A‖_{1→2} = R` and every sparse access `(O_F, O_A)` of `A` (which makes `A`
`d`-sparse), the circuit is a block-encoding of `A′/α` for some `A′` with `‖A′ − A‖ ≤ C ϵ`. -/
theorem theorem_5_3 :
    ∃ c₁ C c₀ : ℝ, 0 < c₁ ∧ 0 < C ∧ 0 < c₀ ∧
      ∀ (N d b : ℕ) (dec : (Fin b → Bool) → ℂ) (a M R ε : ℝ),
        1 ≤ d → 0 < a → 0 < M → 0 < R → 0 < ε → ε ≤ c₀ * a →
        ∃ (circ : OracleCircuit SparseOracle (SparseOracle.space N b) (Fin N)) (α : ℝ),
          c₁ * a ≤ α ∧ α ≤ C * a ∧
          (circ.queryCount : ℝ) ≤
            C * (Real.sqrt d * M / R +
                Real.sqrt d * R / a * ell (Real.sqrt d * M / R) * ell (a / ε)) *
              ell (d * R / ε) * ell (a / ε) ∧
          ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian → ‖A‖ ≤ a → maxNorm A = M →
            norm12 A = R → ∀ acc : SparseAccess N d b dec A,
              ∃ A' : Matrix (Fin N) (Fin N) ℂ,
                circ.IsBlockEncodingAt (sparseOracles acc) α 0 A' ∧ ‖A' - A‖ ≤ C * ε := by sorry

end TransducerLCU
