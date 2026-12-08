-- Prove2me | Theorems.hex_58.hex_91.Thm_TransducerLCU_corollary_5_4
-- name    : TransducerLCU.corollary_5_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:36.800602+00:00
-- url     : https://prove2.me/theorems/589186b7-84ac-5bc5-9b87-f39022d1fa8e
-- title:
--   Corollary 5.4 (sparse block-encoding for normalized matrices) — block-encoding of $A'/\alpha$, $\alpha=O(1)$, $\|A'-A\|\le O(\epsilon)$, $O(\sqrt d\log d\log(d/\epsilon)\log^2(1/\epsilon))$ queries
-- statement:
--   There are universal constants $C>0$ and $c_0>0$ with the following property. Take $N$, $d\ge1$, a $b$-bit entry encoding and $0<\epsilon\le c_0$. There are an oracle circuit in the sparse oracles $(O_F,O_A)$, built from these data only, and a number $\alpha\le C$. The circuit makes at most $C\sqrt d\,\ell(d)\,\ell(d/\epsilon)\,\ell(1/\epsilon)^2$ sparse-oracle calls, where $\ell(x)=\max\{1,\log x\}$. Take any Hermitian $A\in\mathbb C^{N\times N}$ with $\|A\|\le1$ and any sparse access $(O_F,O_A)$ of $A$ (which makes $A$ $d$-sparse). Then the circuit is a block-encoding of $A'/\alpha$ for some $A'$ with $\|A'-A\|\le C\epsilon$. Nothing is assumed known about $\|A\|_{\max}$ or $\|A\|_{1\to2}$.
--
--   Differences from the source:
--   - reading: O(·) / Θ(·) and 'error ≤ O(ϵ)' → one universal constant C > 0 (resp. 0 < c₁, C) fixed before every parameter, oracle and dimension; the error bound uses the same C; reason: standard meaning of the paper's asymptotic statements; the constant is uniform over all instances (planning reading R1)
--   - reading: log x in the query/degree bound → ℓ(x) = max{1, log x} (natural log); reason: the printed logarithms vanish or are negative at admitted boundary values (d = 1, ϵ ≥ 1, T < ϵ, p = 1, √d‖A‖_max = ‖A‖_{1→2}), where the literal bound would allow ≤ 0 queries; the base only changes C (reading R2)
--   - reading: for any 0 < ϵ ≤ O(1) → ∃ universal c₀ > 0, ∀ ϵ with 0 < ϵ ≤ c₀; reason: standard meaning (reading R3)
--   - reading: α = O(1) → α ≤ C, α a public number (depends only on N, d, the encoding and ϵ); reason: α is part of the circuit's specification; O(1) is the universal C (reading R1)
--   - reading: 'we can implement / construct', 'there exists a quantum algorithm', 'the algorithm of Section 4.2' → ∃ an oracle circuit (OracleCircuit term) built from the public data named in the statement, quantified before the hidden oracles, that works for every hidden instance meeting the promises; reason: a circuit chosen after the hidden data could hard-code the answer with 0 queries (reading R4)
--   - reading: 'a block-encoding of A′/α' → IsBlockEncodingAt … α 0 A′, i.e. A′ = α · (⟨0|⊗I)U(|0⟩⊗I); reason: Definition 2.2 with error 0 for A′; the approximation is carried by ‖A′ − A‖ (reading R6)
--   - encoding: sparse oracles O_F|i,ℓ⟩ = |i,f(i,ℓ)⟩ (ℓ ∈ [d]), O_A|i,k,z⟩ = |i,k,z ⊕ A_ik⟩ (z ∈ {0,1}^b) → SparseAccess: ℓ ranges over Fin N and ℓ ↦ f(i,ℓ) is a permutation whose first d values cover every non-zero of row i (padding with zero entries); entries are exact in a public b-bit decoding dec; the bound is uniform in N, b and dec; O_F, O_A, adjoints and controlled versions each count one query; reason: makes O_F a unitary permutation; such data exist exactly when every row has at most d non-zeros (reading R7)
--   - reading: 'queries to the sparse oracle assess to A' → calls to the sparse-access oracles (O_F, O_A); reason: typo 'assess' for 'access'
-- source:
--   arXiv:2609.40073v1, Corollary 5.4, p. 35

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_e3.hex_8f.Def_TransducerLCU_SparseAccess

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Corollary 5.4** (Sparse block-encoding via transducer-based LCU for normalized matrix;
arXiv:2609.40073v1, p. 35). There are universal constants `C > 0` and `c_0 > 0` such that for all
`N`, `d ≥ 1`, every `b`-bit entry encoding `dec` and every `0 < ϵ ≤ c_0`, there are an oracle circuit
in the sparse oracles `(O_F, O_A)`, built from `(N, d, b, dec, ϵ)` only, and a number `α ≤ C`, the
circuit making at most `C √d ℓ(d) ℓ(d/ϵ) ℓ(1/ϵ)²` sparse-oracle calls (`ℓ(x) = max {1, log x}`), such
that for every Hermitian `A ∈ ℂ^{N×N}` with `‖A‖ ≤ 1` and every sparse access `(O_F, O_A)` of `A`
(which makes `A` `d`-sparse), the circuit is a block-encoding of `A′/α` for some `A′` with
`‖A′ − A‖ ≤ C ϵ`. Nothing is assumed known about `‖A‖_max` or `‖A‖_{1→2}`. -/
theorem corollary_5_4 :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
      ∀ (N d b : ℕ) (dec : (Fin b → Bool) → ℂ) (ε : ℝ),
        1 ≤ d → 0 < ε → ε ≤ c₀ →
        ∃ (circ : OracleCircuit SparseOracle (SparseOracle.space N b) (Fin N)) (α : ℝ),
          α ≤ C ∧
          (circ.queryCount : ℝ) ≤
            C * Real.sqrt d * ell d * ell (d / ε) * ell (1 / ε) ^ 2 ∧
          ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian → ‖A‖ ≤ 1 →
            ∀ acc : SparseAccess N d b dec A,
              ∃ A' : Matrix (Fin N) (Fin N) ℂ,
                circ.IsBlockEncodingAt (sparseOracles acc) α 0 A' ∧ ‖A' - A‖ ≤ C * ε := by sorry

end TransducerLCU
