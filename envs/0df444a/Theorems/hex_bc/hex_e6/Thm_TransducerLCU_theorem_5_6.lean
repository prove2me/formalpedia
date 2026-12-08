-- Prove2me | Theorems.hex_bc.hex_e6.Thm_TransducerLCU_theorem_5_6
-- name    : TransducerLCU.theorem_5_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:02.771554+00:00
-- url     : https://prove2.me/theorems/bce68601-32fb-5919-a30e-7df9c2978933
-- title:
--   Theorem 5.6 (sparse quantum linear systems, both parts) — $O(\kappa\sqrt d\,\mathrm{polylog})$ matrix queries; part 2 with $O(1/\sqrt p)$ state-preparation queries
-- statement:
--   There are universal constants $c_0>0$ and $C>0$ with the following property. Take $N\ge1$, $d\ge1$, a $b$-bit entry encoding, $\kappa\ge1$ and $0<\epsilon\le c_0/\kappa$, and write $\ell(x)=\max\{1,\log x\}$. The oracles are $O_F$, $O_A$ and the state preparation $O_b$ (any unitary with $O_b|0\rangle=|b\rangle$). An instance consists of a Hermitian $A\in\mathbb C^{N\times N}$ with $\|A\|=1$ and $\|A^{-1}\|=\kappa$ (condition number $\kappa$), any sparse access of $A$ (which makes $A$ $d$-sparse), and a unit vector $|b\rangle$. The target is $|x\rangle=A^{-1}|b\rangle/\|A^{-1}|b\rangle\|$.
--
--   1. (Discrete adiabatic route.) There is an oracle circuit built from $(N,d,\text{encoding},\kappa,\epsilon)$ with at most $C\kappa\sqrt d\,\ell(d)\,\ell(d\kappa/\epsilon)\,\ell(\kappa/\epsilon)^2\,\ell(1/\epsilon)$ calls to $O_F$, $O_A$ and $O_b$ in total. On every instance it prepares a state $|\tilde x\rangle$ with $\||\tilde x\rangle-|x\rangle\|\le C\epsilon$, heralded with success probability $\ge1/2$ and up to a global phase.
--   2. (Tunable VTAA route; an estimate of $\|A^{-1}|b\rangle\|$ up to a constant factor $c$ is known.) For every $c\ge1$ there is $C_c>0$ such that for every $\nu>0$ there is an oracle circuit built from $(N,d,\text{encoding},\kappa,\epsilon,\nu)$ with the following property. On every instance with $\nu\le\|A^{-1}|b\rangle\|\le c\nu$ it makes at most $C_c\kappa\sqrt d\,\ell(d)\,\ell(d\kappa/\epsilon)\,\ell(\kappa/\epsilon)^2\,\ell(1/p)\,\ell(\ell(1/p)/\epsilon)$ calls to $O_F$ and $O_A$, and at most $C_c/\sqrt p$ calls to $O_b$, where $1/\sqrt p=\|A^{-1}\|/\|A^{-1}|b\rangle\|$. It prepares, in the same sense, $|\tilde x\rangle$ with $\||\tilde x\rangle-|x\rangle\|\le C_c\epsilon$.
--
--   Differences from the source:
--   - reading: O(·) / Θ(·) and 'error ≤ O(ϵ)' → one universal constant C > 0 (resp. 0 < c₁, C) fixed before every parameter, oracle and dimension; the error bound uses the same C; reason: standard meaning of the paper's asymptotic statements; the constant is uniform over all instances (planning reading R1)
--   - reading: log x in the query/degree bound → ℓ(x) = max{1, log x} (natural log); reason: the printed logarithms vanish or are negative at admitted boundary values (d = 1, ϵ ≥ 1, T < ϵ, p = 1, √d‖A‖_max = ‖A‖_{1→2}), where the literal bound would allow ≤ 0 queries; the base only changes C (reading R2)
--   - reading: for any ϵ ≤ O(1/κ) → ∃ universal c₀ > 0, ∀ ϵ with 0 < ϵ ≤ c₀/κ (both parts); reason: standard meaning (reading R3); ϵ > 0 is the target error
--   - reading: 'the discrete adiabatic algorithm can prepare', 'the tunable VTAA approach can achieve the same goal' → ∃ an oracle circuit built from the public data, quantified before the instance (A, its sparse access, O_b, |b⟩); reason: the cited algorithms [27], [19] are not formalized; the content is the existence of a circuit with these resources (reading R4)
--   - reading: prepare a quantum state |x̃⟩ with ‖|x̃⟩ − A⁻¹|b⟩/‖A⁻¹|b⟩‖‖ ≤ O(ϵ) → HeraldedPrep: the ancilla-0 branch of the circuit's output on |0⟩|0⟩ has squared norm ≥ 1/2, and its normalization is within Cϵ of e^{iθ}|x⟩ for some real θ; reason: 'prepare' is not defined in the paper; heralded preparation with constant success probability and free global phase is the platform's QLSP convention (OptimalQLSP); flagged for the moderator (reading R9)
--   - reading: 'an estimate of ‖A⁻¹|b⟩‖ up to constant multiplicative error is known a priori' → ∀ c ≥ 1, ∃ C_c; the circuit receives ν > 0 and must work on instances with ν ≤ ‖A⁻¹|b⟩‖ ≤ cν; p is computed from the true ‖A⁻¹|b⟩‖; reason: constant multiplicative error = a fixed but arbitrary factor c, with constants allowed to depend on it
--   - encoding: O(·) queries 'to the sparse oracle access to A and the state preparation oracle' (part 1) → callsTo O_F + O_A + O_b in total (queryCount) ≤ the bound; reason: a bound on the total bounds each oracle family, and conversely the sum of two bounds is twice the bound
--   - encoding: condition number κ with ‖A‖ = 1; |b⟩ normalized; |0⟩ state → ‖A⁻¹‖ = κ (Matrix inverse), vnorm b = 1, N ≥ 1 with |0⟩ = index 0; reason: κ = ‖A‖‖A⁻¹‖ = ‖A⁻¹‖; ‖A⁻¹‖ = κ ≥ 1 forces A invertible (the junk inverse of a singular matrix is 0); N ≥ 1 is needed for the state |0⟩
--   - encoding: sparse oracles O_F|i,ℓ⟩ = |i,f(i,ℓ)⟩ (ℓ ∈ [d]), O_A|i,k,z⟩ = |i,k,z ⊕ A_ik⟩ (z ∈ {0,1}^b) → SparseAccess: ℓ ranges over Fin N and ℓ ↦ f(i,ℓ) is a permutation whose first d values cover every non-zero of row i (padding with zero entries); entries are exact in a public b-bit decoding dec; the bound is uniform in N, b and dec; O_F, O_A, adjoints and controlled versions each count one query; reason: makes O_F a unitary permutation; such data exist exactly when every row has at most d non-zeros (reading R7)
--   - encoding: queries to the oracle, its inverse and controlled versions → OracleCircuit.queryCount: number of call steps; each step applies the oracle or its adjoint, controlled by a basis predicate of a spectator register (so also ⊗ I), after a fixed relabelling of basis states; all other gates are free unitaries; reason: the paper counts oracle queries only and treats oracle-independent unitaries as free (Section 2.1, p. 10)
-- source:
--   arXiv:2609.40073v1, Theorem 5.6, p. 36

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_fa.hex_6d.Def_TransducerLCU_BlockEncoding
import Definitions.hex_73.hex_c9.Def_TransducerLCU_OracleCircuit
import Definitions.hex_e3.hex_8f.Def_TransducerLCU_SparseAccess
import Definitions.hex_55.hex_e9.Def_TransducerLCU_StatePrep

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TransducerLCU

/-- **Theorem 5.6** (sparse quantum linear systems; arXiv:2609.40073v1, p. 36), both parts. There
are universal constants `c_0 > 0` and `C > 0` such that, for all `N ≥ 1`, `d ≥ 1`, every `b`-bit entry
encoding `dec`, every `κ ≥ 1` and every `0 < ϵ ≤ c_0/κ`, writing `ℓ(x) = max {1, log x}`, the oracles
being `O_F`, `O_A` and the state preparation `O_b` (any unitary with `O_b |0⟩ = |b⟩`), and the
instances being: `A ∈ ℂ^{N×N}` Hermitian with `‖A‖ = 1` and `‖A⁻¹‖ = κ` (condition number `κ`), any
sparse access of `A` (which makes `A` `d`-sparse), and a unit vector `|b⟩`, with target
`|x⟩ = A⁻¹|b⟩/‖A⁻¹|b⟩‖`:

1. (discrete adiabatic route) there is an oracle circuit built from `(N, d, b, dec, κ, ϵ)` with at
   most `C κ √d ℓ(d) ℓ(dκ/ϵ) ℓ(κ/ϵ)² ℓ(1/ϵ)` calls to `O_F`, `O_A` and `O_b` in total, which on every
   instance prepares (heralded, success probability `≥ 1/2`, up to a global phase) a state `|x̃⟩` with
   `‖|x̃⟩ − |x⟩‖ ≤ C ϵ`;
2. (tunable VTAA route; an estimate of `‖A⁻¹|b⟩‖` up to a constant factor `c` is known) for every
   `c ≥ 1` there is `C_c > 0` such that for every `ν > 0` there is an oracle circuit built from
   `(N, d, b, dec, κ, ϵ, ν)` which, on every instance with `ν ≤ ‖A⁻¹|b⟩‖ ≤ c ν`, makes at most
   `C_c κ √d ℓ(d) ℓ(dκ/ϵ) ℓ(κ/ϵ)² ℓ(1/p) ℓ(ℓ(1/p)/ϵ)` calls to `O_F`, `O_A` and at most `C_c/√p` calls
   to `O_b`, where `1/√p = ‖A⁻¹‖/‖A⁻¹|b⟩‖`, and prepares (in the same sense) `|x̃⟩` with
   `‖|x̃⟩ − |x⟩‖ ≤ C_c ϵ`. -/
theorem theorem_5_6 :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
      (∀ (N d b : ℕ) (hN : 0 < N) (dec : (Fin b → Bool) → ℂ) (κ ε : ℝ),
        1 ≤ d → 1 ≤ κ → 0 < ε → ε ≤ c₀ / κ →
        ∃ circ : OracleCircuit QLSPOracle (QLSPOracle.space N b) (Fin N),
          (circ.queryCount : ℝ) ≤
            C * κ * Real.sqrt d * ell d * ell (d * κ / ε) * ell (κ / ε) ^ 2 * ell (1 / ε) ∧
          ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian → ‖A‖ = 1 → ‖A⁻¹‖ = κ →
            ∀ (acc : SparseAccess N d b dec A) (Ob : Matrix (Fin N) (Fin N) ℂ) (bv : Fin N → ℂ),
              Ob ∈ Matrix.unitaryGroup (Fin N) ℂ → vnorm bv = 1 → (∀ i, Ob i ⟨0, hN⟩ = bv i) →
              HeraldedPrep (circ.eval (qlspOracles acc Ob)) 0 ⟨0, hN⟩
                (fun i => (A⁻¹ *ᵥ bv) i / (vnorm (A⁻¹ *ᵥ bv) : ℂ)) (C * ε)) ∧
      (∀ c : ℝ, 1 ≤ c → ∃ Cc : ℝ, 0 < Cc ∧
        ∀ (N d b : ℕ) (hN : 0 < N) (dec : (Fin b → Bool) → ℂ) (κ ε ν : ℝ),
          1 ≤ d → 1 ≤ κ → 0 < ε → ε ≤ c₀ / κ → 0 < ν →
          ∃ circ : OracleCircuit QLSPOracle (QLSPOracle.space N b) (Fin N),
            ∀ (A : Matrix (Fin N) (Fin N) ℂ), A.IsHermitian → ‖A‖ = 1 → ‖A⁻¹‖ = κ →
              ∀ (acc : SparseAccess N d b dec A) (Ob : Matrix (Fin N) (Fin N) ℂ)
                (bv : Fin N → ℂ),
                Ob ∈ Matrix.unitaryGroup (Fin N) ℂ → vnorm bv = 1 → (∀ i, Ob i ⟨0, hN⟩ = bv i) →
                ν ≤ vnorm (A⁻¹ *ᵥ bv) → vnorm (A⁻¹ *ᵥ bv) ≤ c * ν →
                let p : ℝ := (vnorm (A⁻¹ *ᵥ bv) / κ) ^ 2
                ((circ.callsTo QLSPOracle.F + circ.callsTo QLSPOracle.A : ℕ) : ℝ) ≤
                  Cc * κ * Real.sqrt d * ell d * ell (d * κ / ε) * ell (κ / ε) ^ 2 *
                    ell (1 / p) * ell (ell (1 / p) / ε) ∧
                (circ.callsTo QLSPOracle.b : ℝ) ≤ Cc / Real.sqrt p ∧
                HeraldedPrep (circ.eval (qlspOracles acc Ob)) 0 ⟨0, hN⟩
                  (fun i => (A⁻¹ *ᵥ bv) i / (vnorm (A⁻¹ *ᵥ bv) : ℂ)) (Cc * ε)) := by sorry

end TransducerLCU
