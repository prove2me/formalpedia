-- Prove2me | Theorems.hex_54.hex_93.Thm_TransducerLCU_theorem_5_5
-- name    : TransducerLCU.theorem_5_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:44.098635+00:00
-- url     : https://prove2.me/theorems/5493b63f-65d0-5115-b58c-e76642c73105
-- title:
--   Theorem 5.5 (sparse Hamiltonian simulation) — block-encoding of $V$ with $\|V-e^{-iAT}\|\le O(\epsilon)$ using $O((T+\log(1/\epsilon))\sqrt d\log d\log(dT/\epsilon)\log^2(T/\epsilon))$ queries
-- statement:
--   There is a universal constant $C>0$ with the following property. Take $N$, $d\ge1$, a $b$-bit entry encoding, an evolution time $T>0$ and a target error $\epsilon>0$. There is an oracle circuit in the sparse oracles $(O_F,O_A)$, built from these data only, making at most $C(T+\ell(1/\epsilon))\sqrt d\,\ell(d)\,\ell(dT/\epsilon)\,\ell(T/\epsilon)^2$ sparse-oracle calls, where $\ell(x)=\max\{1,\log x\}$. Take any Hermitian $A\in\mathbb C^{N\times N}$ with $\|A\|\le1$ and any sparse access $(O_F,O_A)$ of $A$ (which makes $A$ $d$-sparse). Then the circuit is a block-encoding (normalization $1$) of some $V$ with $\|V-e^{-iAT}\|\le C\epsilon$.
--
--   Differences from the source:
--   - reading: O(·) / Θ(·) and 'error ≤ O(ϵ)' → one universal constant C > 0 (resp. 0 < c₁, C) fixed before every parameter, oracle and dimension; the error bound uses the same C; reason: standard meaning of the paper's asymptotic statements; the constant is uniform over all instances (planning reading R1)
--   - reading: log x in the query/degree bound → ℓ(x) = max{1, log x} (natural log); reason: the printed logarithms vanish or are negative at admitted boundary values (d = 1, ϵ ≥ 1, T < ϵ, p = 1, √d‖A‖_max = ‖A‖_{1→2}), where the literal bound would allow ≤ 0 queries; the base only changes C (reading R2)
--   - reading: 'we can implement / construct', 'there exists a quantum algorithm', 'the algorithm of Section 4.2' → ∃ an oracle circuit (OracleCircuit term) built from the public data named in the statement, quantified before the hidden oracles, that works for every hidden instance meeting the promises; reason: a circuit chosen after the hidden data could hard-code the answer with 0 queries (reading R4)
--   - reading: 'a block-encoding of X' (no normalization named) → IsBlockEncodingAt … 1 0 X: unitary, ancilla zero state 0, block exactly X; reason: normalization 1 and exact block; the approximation is carried by the separate norm bound on X (reading R6)
--   - encoding: sparse oracles O_F|i,ℓ⟩ = |i,f(i,ℓ)⟩ (ℓ ∈ [d]), O_A|i,k,z⟩ = |i,k,z ⊕ A_ik⟩ (z ∈ {0,1}^b) → SparseAccess: ℓ ranges over Fin N and ℓ ↦ f(i,ℓ) is a permutation whose first d values cover every non-zero of row i (padding with zero entries); entries are exact in a public b-bit decoding dec; the bound is uniform in N, b and dec; O_F, O_A, adjoints and controlled versions each count one query; reason: makes O_F a unitary permutation; such data exist exactly when every row has at most d non-zeros (reading R7)
--   - reading: 'd-sparse Hamiltonian', evolution time T, target error ϵ → A Hermitian; hypotheses 0 < T and 0 < ϵ; reason: Section 5.2 (p. 35) states the problem 'for an evolution time T > 0 and a target error ϵ > 0'; a Hamiltonian is a Hermitian matrix
--   - encoding: e^{−iAT} → NormedSpace.exp (−((T·i) • A)), the matrix exponential; reason: Lean's exponential series; same matrix
-- source:
--   arXiv:2609.40073v1, Theorem 5.5, p. 35

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_e3.hex_8f.Def_TransducerLCU_SparseAccess

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Theorem 5.5** (sparse Hamiltonian simulation; arXiv:2609.40073v1, p. 35). There is a universal
constant `C > 0` such that for all `N`, `d ≥ 1`, every `b`-bit entry encoding `dec`, every evolution time
`T > 0` and every target error `ϵ > 0`, there is an oracle circuit in the sparse oracles `(O_F, O_A)`,
built from `(N, d, b, dec, T, ϵ)` only, making at most
`C (T + ℓ(1/ϵ)) √d ℓ(d) ℓ(dT/ϵ) ℓ(T/ϵ)²` sparse-oracle calls (`ℓ(x) = max {1, log x}`), such that for
every Hermitian `A ∈ ℂ^{N×N}` with `‖A‖ ≤ 1` and every sparse access `(O_F, O_A)` of `A` (which makes
`A` `d`-sparse), the circuit is a block-encoding (normalization `1`) of some `V` with
`‖V − e^{−iAT}‖ ≤ C ϵ`. -/
theorem theorem_5_5 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N d b : ℕ) (dec : (Fin b → Bool) → ℂ) (T ε : ℝ),
        1 ≤ d → 0 < T → 0 < ε →
        ∃ circ : OracleCircuit SparseOracle (SparseOracle.space N b) (Fin N),
          (circ.queryCount : ℝ) ≤
            C * (T + ell (1 / ε)) * Real.sqrt d * ell d * ell (d * T / ε) * ell (T / ε) ^ 2 ∧
          ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian → ‖A‖ ≤ 1 →
            ∀ acc : SparseAccess N d b dec A,
              ∃ V : Matrix (Fin N) (Fin N) ℂ,
                circ.IsBlockEncodingAt (sparseOracles acc) 1 0 V ∧
                ‖V - NormedSpace.exp (-(((T : ℂ) * Complex.I) • A))‖ ≤ C * ε := by sorry

end TransducerLCU
