-- Prove2me | Theorems.hex_a6.hex_f1.Thm_TransducerLCU_theorem_3_5
-- name    : TransducerLCU.theorem_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:12.757977+00:00
-- url     : https://prove2.me/theorems/a6f16a4c-46e9-5d7f-b13d-d3355132be65
-- title:
--   Theorem 3.5 (high-order finite reuse; corrected: $\max\{1,\hat K\}$ in the query bound) — block-encoding of $\tilde V$ with $\|\tilde V-V\|\le O(\epsilon)$ using $O(K(S)\log(1/\epsilon))$ queries
-- statement:
--   There is a universal constant $C>0$ with the following property. Take finite-dimensional $H_{\mathrm{pub}}$, $H_{\mathrm{priv}}$, a known bound $\hat K>0$ and $\epsilon>0$. There is an oracle circuit, built from these data only, making at most $C\max\{1,\hat K\}\,\ell(1/\epsilon)$ calls to the oracle $S$; calls of $S$, $S^\dagger$ and controlled versions each count one, and $\ell(x)=\max\{1,\log x\}$. For every transducer $S=[D,E;B,T]$ of $V$ (with some catalyst map) with $I-T$ invertible and $K(S)=\|(I-T)^{-1}\|\le\hat K$, the circuit instantiated at $S$ is a block-encoding (normalization $1$) of some $\tilde V$ with $\|\tilde V-V\|\le C\epsilon$.
--
--   Differences from the source:
--   - correction: O(K(S) log(1/ϵ)) queries → at most C · max{1, K̂} · ℓ(1/ϵ) queries; reason: for H_priv = {0} (allowed by Definition 2.5) every unitary S = V is a transducer of itself with I − T invertible and K(S) = 0, so the printed bound allows 0 queries, but a 0-query circuit cannot block-encode every hidden unitary V to error Cϵ < 1. If H_priv ≠ {0}, then ‖T‖ ≤ 1 gives K(S) ≥ 1/‖I − T‖ ≥ 1/2, so max{1, K̂} ≤ 2K̂ and the bound is the printed one up to the constant. Excluded cases: none; only the degenerate H_priv = {0} bound changes
--   - generalization: K(S) (the circuit is built with K(S)) → a known bound K̂ ≥ K(S) is an input; the circuit works for every S with K(S) ≤ K̂; reason: Section 1.3 (p. 9): 'a bound K ≥ ‖(I − T)⁻¹‖ on the resolvent is known'; K̂ = K(S) is the printed case (reading R5)
--   - reading: O(·) / Θ(·) and 'error ≤ O(ϵ)' → one universal constant C > 0 (resp. 0 < c₁, C) fixed before every parameter, oracle and dimension; the error bound uses the same C; reason: standard meaning of the paper's asymptotic statements; the constant is uniform over all instances (planning reading R1)
--   - reading: log x in the query/degree bound → ℓ(x) = max{1, log x} (natural log); reason: the printed logarithms vanish or are negative at admitted boundary values (d = 1, ϵ ≥ 1, T < ϵ, p = 1, √d‖A‖_max = ‖A‖_{1→2}), where the literal bound would allow ≤ 0 queries; the base only changes C (reading R2)
--   - reading: 'we can implement / construct', 'there exists a quantum algorithm', 'the algorithm of Section 4.2' → ∃ an oracle circuit (OracleCircuit term) built from the public data named in the statement, quantified before the hidden oracles, that works for every hidden instance meeting the promises; reason: a circuit chosen after the hidden data could hard-code the answer with 0 queries (reading R4)
--   - reading: 'a block-encoding of X' (no normalization named) → IsBlockEncodingAt … 1 0 X: unitary, ancilla zero state 0, block exactly X; reason: normalization 1 and exact block; the approximation is carried by the separate norm bound on X (reading R6)
--   - encoding: queries to the oracle, its inverse and controlled versions → OracleCircuit.queryCount: number of call steps; each step applies the oracle or its adjoint, controlled by a basis predicate of a spectator register (so also ⊗ I), after a fixed relabelling of basis states; all other gates are free unitaries; reason: the paper counts oracle queries only and treats oracle-independent unitaries as free (Section 2.1, p. 10)
--   - encoding: finite-dimensional Hilbert spaces / qubit registers, operators, spectral norm → coordinate spaces over finite index types (any dimension), complex matrices, the L2 operator norm (Matrix.Norms.L2Operator); reason: Lean convention; same instances (s qubits is the index type Fin (2^s))
-- source:
--   arXiv:2609.40073v1, Theorem 3.5, p. 23

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Theorem 3.5** (High-order finite reuse; arXiv:2609.40073v1, p. 23), with a known bound
`K̂ ≥ K(S)` and the boundary repaired by `max {1, K̂}`. There is a universal constant `C > 0` such that
for all finite-dimensional `H_pub`, `H_priv`, every `K̂ > 0` and every `ϵ > 0` there is an oracle
circuit, built from these data only, making at most `C · max {1, K̂} · ℓ(1/ϵ)` calls to the oracle `S`
(calls of `S`, `S†` and controlled versions each count one; `ℓ(x) = max {1, log x}`), such that for
every transducer `S = [D, E; B, T]` of `V` (with some catalyst map) with `I − T` invertible and
`K(S) = ‖(I − T)⁻¹‖ ≤ K̂`, the circuit instantiated at `S` is a block-encoding (normalization `1`) of
some `Ṽ` with `‖Ṽ − V‖ ≤ C ϵ`. -/
theorem theorem_3_5 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (Khat ε : ℝ),
        0 < Khat → 0 < ε →
        ∃ circ : OracleCircuit Unit (fun _ => ι ⊕ κ) ι,
          (circ.queryCount : ℝ) ≤ C * max 1 Khat * ell (1 / ε) ∧
          ∀ (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (V : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ),
            IsTransducer S V Γ → IsUnit (1 - tBlock S) → resolventNorm S ≤ Khat →
            ∃ Vt : Matrix ι ι ℂ, circ.IsBlockEncodingAt (fun _ => S) 1 0 Vt ∧
              ‖Vt - V‖ ≤ C * ε := by sorry

end TransducerLCU
