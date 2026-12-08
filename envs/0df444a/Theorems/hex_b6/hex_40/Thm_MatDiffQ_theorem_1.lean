-- Prove2me | Theorems.hex_b6.hex_40.Thm_MatDiffQ_theorem_1
-- name    : MatDiffQ.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:22.075574+00:00
-- url     : https://prove2.me/theorems/b6406344-e6f4-507f-8e51-9070d3383c6c
-- title:
--   Theorem 1 — ⟨ϕ|X(t)|ψ⟩ to error ϵ w.p. ≥ 2/3 with Õ(cL/ϵ·max{1,tµ}) queries; gates polylog larger (corrected: tµ ↦ max{1, tµ})
-- statement:
--   There are universal constants $C_0,\kappa>0$ such that for all $n,\mathrm{nanc}$, $t\ge0$, $\epsilon>0$, $a,b,c,d>0$ and real $\xi_A,\xi_B$ there is an oracle circuit, chosen from these public data only, with the following property. Let $\mu=\max\{a,b\}$, $L=\max_{Y\in\{A,B\}}\big(\int_0^tds\,e^{2s\xi_Y}+\tfrac dce^{2t\xi_Y}\big)$, $g=\tfrac{cL}{\epsilon}\max\{1,t\mu\}$, $\Lambda_q=\sum_x(\ell(x)+\ell(1/x))$ over $x\in\{t,a,b,c,d,\epsilon,L\}$ and $\Lambda$ the same sum over $x\in\{t,a,b,c,d,\epsilon,L,2^n,2^{\mathrm{nanc}}\}$. For every instance of Problem 1 ($U_A,U_B,U_C,U_D$ exact block-encodings of $A/a,B/b,C/c,D/d$ on $n$ system qubits with nanc ancillas, $U_\phi|0\rangle=\phi$, $U_\psi|0\rangle=\psi$) with $\mathrm{lognorm}(A)\le\xi_A$, $\mathrm{lognorm}(B)\le\xi_B$, the circuit outputs $z$ with $|z-\langle\phi|X(t)|\psi\rangle|\le\epsilon$ with probability at least $2/3$, where $X$ solves $\dot X=A^\dagger X+XB+C$, $X(0)=D$ (Eq. (2)). It makes at most $C_0g\Lambda_q^\kappa$ queries to $U_A,U_B,U_C,U_D,U_\phi,U_\psi$ and their inverses in total, and uses at most $C_0g\Lambda^\kappa$ additional one- and two-qubit gates.
--
--   Differences from the source:
--   - correction: tµ (can fall below 1) → max{1, tµ}; reason: P2: at t = 0 the printed bound allows fewer than one query/gate, but estimating ⟨ϕ|D|ψ⟩ to ϵ < d needs Ω(d/ϵ) queries; identical for values ≥ 1, the paper's regime (M = ⌈tµ⌉ > 1)
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: Õ(g) / 'polylogarithmic factors' → ≤ C₀ · g · Λ^κ with universal C₀, κ and Λ_q (queries) = ∑ₓ (ℓ(x) + ℓ(1/x)) over t, a, b, c, d, ϵ, L and Λ (gates) over t, a, b, c, d, ϵ, L, N = 2ⁿ, 2^{nanc}; reason: R3: the hidden factors are polylogarithmic in the statement's parameters; the query bound carries no N or nanc dependence (p. 1: only the gate complexities contain poly(n) factors; Theorems 12-13 count queries independently of n), while the gate bound may carry poly(n, nanc)
--   - reading: 'w.h.p.' (no confidence stated) → success probability at least 2/3; reason: R4: the confidence of Theorems 12, 13 behind Theorem 1
--   - reading: L = max_{Y∈{A,B}} ∫₀ᵗ ds e^{2sξ_Y} + (d/c) e^{2tξ_Y} → the maximum over Y of the whole sum; reason: R11: the max applies to both terms (as in (A133))
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - reading: queries to the available block-encodings and inverses → queries may be controlled (each controlled use counted as one query); reason: Theorem 13, the precise form behind Theorem 1, uses controlled versions
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
--   - encoding: a ≥ ‖A‖, b ≥ ‖B‖, c ≥ ‖C‖, d ≥ ‖D‖, unit ϕ, ψ → not stated separately: an exact block-encoding of A/a forces ‖A‖ ≤ a and U_ϕ|0⟩ = ϕ forces ‖ϕ‖ = 1; reason: each hypothesis is implied by the access hypothesis; same instances
--   - encoding: block-encodings using at most a ≥ 0 ancilla qubits → block-encodings with exactly nanc ancilla qubits, for every nanc ≥ 0; reason: every count is covered by its own nanc; the bounds are monotone in nanc
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Theorem 1, p. 2

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Theorem 1** (arXiv:2605.16195v1, p. 2), **corrected: `tµ` read as `max{1, tµ}`**. Let
`µ = max{a, b}` and `L = max_{Y∈{A,B}} (∫₀ᵗ ds e^{2sξ_Y} + (d/c) e^{2tξ_Y})`, where `ξ_Y` is a
known upper bound on the log-norm of `Y`. Then Problem 1 can be solved with probability at least
`2/3` using `Õ(cL/ϵ × max{1, tµ})` queries to the available block-encodings, state
preparations and inverses; the number of arbitrary (one- and two-qubit) gates is larger than
the query complexity by polylogarithmic factors. Here `Õ(g)` is `≤ C₀ g Λ_q^κ` for the queries
and `≤ C₀ g Λ^κ` for the gates, with universal `C₀, κ`, `Λ_q = ∑_x (ℓ(x) + ℓ(1/x))` over
`t, a, b, c, d, ϵ, L` (the query count does not grow with `n`) and `Λ` the same sum with
`N = 2ⁿ, 2^{nanc}` added (the gate count may carry `poly(n)`, p. 1); the circuit is chosen from
these public data before the hidden instance. -/
theorem theorem_1 :
    ∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
      ∀ (n nanc : ℕ) (t ε a b c d ξA ξB : ℝ),
        0 ≤ t → 0 < ε → 0 < a → 0 < b → 0 < c → 0 < d →
        let μ := max a b
        let L := max (intExp2 ξA t + d / c * Real.exp (2 * t * ξA))
          (intExp2 ξB t + d / c * Real.exp (2 * t * ξB))
        let g := c * L / ε * max 1 (t * μ)
        let Λq := polyLogArg [t, a, b, c, d, ε, L]
        let Λ := polyLogArg [t, a, b, c, d, ε, L, (2 : ℝ) ^ n, (2 : ℝ) ^ nanc]
        ∃ circ : OracleCircuit Orc (width n nanc) ℂ,
          (totalQueries circ.gates : ℝ) ≤ C₀ * g * Λq ^ κ ∧
          (gateCount circ.gates : ℝ) ≤ C₀ * g * Λ ^ κ ∧
          ∀ (A B C D : Op n) (ϕ ψ : Bits n → ℂ) (O : ∀ j, Op (width n nanc j)),
            Access n nanc a b c d A B C D ϕ ψ O → LogNormLE A ξA → LogNormLE B ξB →
            2 / 3 ≤ circ.prob O (fun z => ‖z - braket ϕ (solX A B C D t) ψ‖ ≤ ε) := by sorry

end MatDiffQ
