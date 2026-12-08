-- Prove2me | Theorems.hex_5a.hex_5f.Thm_MatDiffQ_theorem_13
-- name    : MatDiffQ.theorem_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:32:55.684759+00:00
-- url     : https://prove2.me/theorems/5a5f9427-61df-582f-a859-002f8ba1a9e8
-- title:
--   Theorem 13 — LCHS approach: O(cL₂/ϵ) and O(cL₂/ϵ·tµ·log(cL₂/ϵ)) queries, Õ(cL₂/ϵ·(tµ+µd/c)) gates (corrected: gate factor max{1, tµ + µd/c})
-- statement:
--   There are universal constants $C_0,\kappa>0$ such that for all $n,\mathrm{nanc}$, $t\ge0$, $\epsilon>0$, $a,b,c,d>0$ and known log-norm bounds $\xi_A,\xi_B$, with $\mu=\max\{a,b\}$, $L_2=\sqrt{(\int_0^te^{2s\xi_A}ds+\frac dce^{2t\xi_A})(\int_0^te^{2s\xi_B}ds+\frac dce^{2t\xi_B})}$ and $\Lambda$ over $\{t,a,b,c,d,\epsilon,L_2,2^n,2^{\mathrm{nanc}}\}$, there is an oracle circuit that for every instance of Problem 1 with $\mathrm{lognorm}(A)\le\xi_A$, $\mathrm{lognorm}(B)\le\xi_B$ estimates $\langle\phi|X(t)|\psi\rangle$ within $\epsilon$ with probability at least $2/3$, using at most $C_0\max\{1,cL_2/\epsilon\}$ queries to each of (controlled) $U_\phi,U_\psi,U_C,U_D$ and inverses, at most $C_0\frac{cL_2}{\epsilon}t\mu\,\ell(cL_2/\epsilon)$ queries to each of (controlled) $U_A,U_B$ and inverses, and at most $C_0\frac{cL_2}{\epsilon}\max\{1,t\mu+\mu d/c\}\Lambda^\kappa(1+\mathrm{nanc})$ additional gates.
--
--   Differences from the source:
--   - correction: tµ + µd/c (gate bound) (can fall below 1) → max{1, tµ + µd/c (gate bound)}; reason: P2: at t = 0 the printed bound allows fewer than one query/gate, but estimating ⟨ϕ|D|ψ⟩ to ϵ < d needs Ω(d/ϵ) queries; identical for values ≥ 1, the paper's regime (M = ⌈tµ⌉ > 1)
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: O(cL₂/ϵ) → C₀ · max{1, cL₂/ϵ}; reason: R13: O-notation is about large values; one query is unavoidable when the bound falls below 1
--   - reading: Õ(g) / 'polylogarithmic factors' → ≤ C₀ · g · Λ^κ with universal C₀, κ and Λ = ∑ₓ (ℓ(x) + ℓ(1/x)) over t, a, b, c, d, ϵ, L₂, 2ⁿ, 2^{nanc}; reason: R3: the hidden factors are polylogarithmic in the statement's parameters, N and 2^{nanc} (the poly(n) of p. 2)
--   - reading: gate counts that ignore the number of block-encoding ancilla qubits ('we will ignore the dependence on a', p. 17) → the gate bound carries a factor (1 + nanc); reason: R8b: the dropped ancilla dependence is at most linear (reflections on the ancilla register)
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
--   - encoding: a ≥ ‖A‖, b ≥ ‖B‖, c ≥ ‖C‖, d ≥ ‖D‖, unit ϕ, ψ → not stated separately: an exact block-encoding of A/a forces ‖A‖ ≤ a and U_ϕ|0⟩ = ϕ forces ‖ϕ‖ = 1; reason: each hypothesis is implied by the access hypothesis; same instances
--   - encoding: block-encodings using at most a ≥ 0 ancilla qubits → block-encodings with exactly nanc ancilla qubits, for every nanc ≥ 0; reason: every count is covered by its own nanc; the bounds are monotone in nanc
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Theorem 13, p. 26

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Theorem 13** (Cost of estimating a matrix entry in the time-independent setting (LCHS
approach); arXiv:2605.16195v1, p. 26). There are universal constants `C₀, κ` such that: for
all `n, nanc`, `t ≥ 0`, `ϵ > 0`, `a, b, c, d > 0` and known log-norm bounds `ξ_A, ξ_B`, with
`µ = max{a, b}` and `L₂ = √((∫₀ᵗ e^{2sξ_A} ds + (d/c) e^{2tξ_A})(∫₀ᵗ e^{2sξ_B} ds + (d/c) e^{2tξ_B}))`,
there is an oracle circuit that, for every instance of Problem 1 (block-encodings
`U_A, U_B, U_C, U_D` of `A/a, B/b, C/c, D/d` with `nanc` ancillas, state preparations `U_ϕ, U_ψ`)
with `log-norm(A) ≤ ξ_A` and `log-norm(B) ≤ ξ_B`, outputs an estimate of `⟨ϕ|X(t)|ψ⟩` within
additive error `ϵ` with probability at least `2/3`, using `O(cL₂/ϵ)` queries to (controlled)
`U_ϕ, U_ψ, U_C, U_D` and inverses (each), `O(cL₂/ϵ × tµ × log(cL₂/ϵ))` queries to (controlled)
`U_A, U_B` and inverses (each), and `Õ(cL₂/ϵ × (tµ + µd/c))` additional primitive gates
(`O(g)` for a query count read as `C₀ max{1, g}`; `tµ + µd/c` read as `max{1, tµ + µd/c}`;
`Õ` as the factor `Λ^κ`, `Λ = ∑_x (ℓ(x) + ℓ(1/x))` over `t, a, b, c, d, ϵ, L₂, 2ⁿ, 2^{nanc}`;
gate count with the factor `1 + nanc`). -/
theorem theorem_13 :
    ∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
      ∀ (n nanc : ℕ) (t ε a b c d ξA ξB : ℝ),
        0 ≤ t → 0 < ε → 0 < a → 0 < b → 0 < c → 0 < d →
        let μ := max a b
        let L2 := Real.sqrt ((intExp2 ξA t + d / c * Real.exp (2 * t * ξA)) *
          (intExp2 ξB t + d / c * Real.exp (2 * t * ξB)))
        let Λ := polyLogArg [t, a, b, c, d, ε, L2, (2 : ℝ) ^ n, (2 : ℝ) ^ nanc]
        ∃ circ : OracleCircuit Orc (width n nanc) ℂ,
          (∀ j ∈ [Orc.phi, Orc.psi, Orc.C, Orc.D],
            (queries circ.gates j : ℝ) ≤ C₀ * max 1 (c * L2 / ε)) ∧
          (∀ j ∈ [Orc.A, Orc.B],
            (queries circ.gates j : ℝ) ≤ C₀ * (c * L2 / ε) * (t * μ) * ell (c * L2 / ε)) ∧
          (gateCount circ.gates : ℝ) ≤
            C₀ * (c * L2 / ε) * max 1 (t * μ + μ * d / c) * Λ ^ κ * (1 + nanc) ∧
          ∀ (A B C D : Op n) (ϕ ψ : Bits n → ℂ) (O : ∀ j, Op (width n nanc j)),
            Access n nanc a b c d A B C D ϕ ψ O → LogNormLE A ξA → LogNormLE B ξB →
            2 / 3 ≤ circ.prob O (fun z => ‖z - braket ϕ (solX A B C D t) ψ‖ ≤ ε) := by sorry

end MatDiffQ
