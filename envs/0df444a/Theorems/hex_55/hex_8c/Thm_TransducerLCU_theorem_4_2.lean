-- Prove2me | Theorems.hex_55.hex_8c.Thm_TransducerLCU_theorem_4_2
-- name    : TransducerLCU.theorem_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:02.031345+00:00
-- url     : https://prove2.me/theorems/558cc80f-67ea-51e5-a402-496dc274d443
-- title:
--   Theorem 4.2 (complexity estimate of the transducer-based LCU) — block-encoding of $A'\approx A/(16a)$ with $O(C_{\max}\log(1/\epsilon)+(\lambda/a)\bar C\log^2(1/\epsilon))$ queries
-- statement:
--   There is a universal constant $C>0$ such that the following holds. Let $U_j$ ($j$ in a finite index set) be circuits of Assumption 2.1 on signal $\otimes$ system, with $C_j$ oracle slots over $r$ hidden primitive oracles. Let $c_j>0$ and $\alpha_j>0$, and put $\lambda=\sum_jc_j\alpha_j$, $C_{\max}=\max_jC_j$ and $\bar C=\sum_jc_j\alpha_jC_j/\lambda$. Let $a>0$ be the known bound with $a\le\lambda$ (Section 4.2), and let $\epsilon>0$.
--
--   Then there is an oracle circuit, built from these public data only, whose oracle is the coherent select $\mathrm{Sel}_Q=\sum_{j,k}|j,k\rangle\langle j,k|\otimes Q_j^{[k]}$. It makes at most
--   $$C\Big(C_{\max}\,\ell(1/\epsilon)+\frac\lambda a\,\bar C\,\ell(1/\epsilon)^2\Big)$$
--   calls, where $\ell(x)=\max\{1,\log x\}$. Take any instance of the primitive oracles (unitaries) for which every $U_j$ is a Hermitian block-encoding of $A_j/\alpha_j$ and $A=\sum_jc_jA_j$ has $\|A\|\le a$. At every such instance the circuit is a block-encoding (normalization $1$) of some $A'$ with $\|A'-A/(16a)\|\le C\epsilon$.
--
--   Differences from the source:
--   - reading: O(·) / Θ(·) and 'error ≤ O(ϵ)' → one universal constant C > 0 (resp. 0 < c₁, C) fixed before every parameter, oracle and dimension; the error bound uses the same C; reason: standard meaning of the paper's asymptotic statements; the constant is uniform over all instances (planning reading R1)
--   - reading: log x in the query/degree bound → ℓ(x) = max{1, log x} (natural log); reason: the printed logarithms vanish or are negative at admitted boundary values (d = 1, ϵ ≥ 1, T < ϵ, p = 1, √d‖A‖_max = ‖A‖_{1→2}), where the literal bound would allow ≤ 0 queries; the base only changes C (reading R2)
--   - reading: 'we can implement / construct', 'there exists a quantum algorithm', 'the algorithm of Section 4.2' → ∃ an oracle circuit (OracleCircuit term) built from the public data named in the statement, quantified before the hidden oracles, that works for every hidden instance meeting the promises; reason: a circuit chosen after the hidden data could hard-code the answer with 0 queries (reading R4)
--   - reading: 'a block-encoding of X' (no normalization named) → IsBlockEncodingAt … 1 0 X: unitary, ancilla zero state 0, block exactly X; reason: normalization 1 and exact block; the approximation is carried by the separate norm bound on X (reading R6)
--   - encoding: queries to the primitive oracles → calls to the coherent select Sel_Q (its adjoint and controlled versions included, OracleCircuit.queryCount); reason: each Sel_Q call costs O(1) primitive queries by Assumption 2.1, so the counts agree up to the constant (reading R8)
--   - reading: a known upper bound a ≥ ‖A‖ → 0 < a and a ≤ λ as hypotheses, a public input of the circuit; reason: Section 4.2 (p. 29) assumes 'a ≤ λ as λ is the naive upper bound' for the algorithm the theorem analyses; a > 0 because the target is A/(16a) (standing assumption, trap 19)
--   - encoding: U_j a Hermitian block-encoding of A_j/α_j satisfying Assumption 2.1 with query complexity C_j → U_j = U_j(P) from public circuit data with C_j slots, unitary primitives P on the common signal ⊗ system register, IsHermitianBlockEncoding (U_j(P)) sig0 (α_j⁻¹ A_j); reason: a primitive on a sub-register is P ⊗ I; J = |index set| ≥ 1 follows from 0 < a ≤ λ
--   - encoding: queries to the oracle, its inverse and controlled versions → OracleCircuit.queryCount: number of call steps; each step applies the oracle or its adjoint, controlled by a basis predicate of a spectator register (so also ⊗ I), after a fixed relabelling of basis states; all other gates are free unitaries; reason: the paper counts oracle queries only and treats oracle-independent unitaries as free (Section 2.1, p. 10)
-- source:
--   arXiv:2609.40073v1, Theorem 4.2, p. 30

import Mathlib
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Theorem 4.2** (Complexity estimate of the transducer-based LCU; arXiv:2609.40073v1, p. 30).
There is a universal constant `C > 0` such that the following holds. Let `U_j` (`j` in a finite
index set, `J ≥ 0` circuits) be circuits of Assumption 2.1 on `signal ⊗ system` with `C_j` oracle
slots over `r` hidden primitive oracles, let `c_j > 0`, `α_j > 0`, `λ = Σ_j c_j α_j`,
`C_max = max_j C_j`, `C̄ = Σ_j c_j α_j C_j / λ`, let `a > 0` be the known bound with `a ≤ λ`
(Section 4.2), and `ϵ > 0`. Then there is an oracle circuit, built from these public data only,
whose oracle is the coherent select `Sel_Q = Σ_{j,k} |j,k⟩⟨j,k| ⊗ Q_j^[k]`, with at most
`C (C_max ℓ(1/ϵ) + (λ/a) C̄ ℓ(1/ϵ)²)` calls (`ℓ(x) = max {1, log x}`), such that for every instance of
the primitive oracles (unitaries) for which every `U_j` is a Hermitian block-encoding of
`A_j/α_j` and `A = Σ_j c_j A_j` has `‖A‖ ≤ a`, the circuit is a block-encoding (normalization `1`) of
some `A′` with `‖A′ − A/(16a)‖ ≤ C ϵ`. -/
theorem theorem_4_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
        [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
        (c α : Ix → ℝ) (a ε : ℝ),
        (∀ j, 0 < c j) → (∀ j, 0 < α j) → 0 < a → a ≤ ∑ j, c j * α j → 0 < ε →
        ∃ circ : OracleCircuit Unit (fun _ => D.SelIdx × (Sig × Sys)) Sys,
          (circ.queryCount : ℝ) ≤
            C * (D.Cmax * ell (1 / ε) +
              (∑ j, c j * α j) / a * ((∑ j, c j * α j * D.C j) / ∑ j, c j * α j) *
                ell (1 / ε) ^ 2) ∧
          ∀ (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) (Am : Ix → Matrix Sys Sys ℂ),
            (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
            (∀ j, IsHermitianBlockEncoding (D.U P j) sig0 (((α j)⁻¹ : ℂ) • Am j)) →
            ‖∑ j, (c j : ℂ) • Am j‖ ≤ a →
            ∃ A' : Matrix Sys Sys ℂ, circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0 A' ∧
              ‖A' - ((16 * a)⁻¹ : ℂ) • ∑ j, (c j : ℂ) • Am j‖ ≤ C * ε := by sorry

end TransducerLCU
