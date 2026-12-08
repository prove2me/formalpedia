-- Prove2me | Theorems.hex_58.hex_41.Thm_MatDiffQ_theorem_12
-- name    : MatDiffQ.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:33:31.692026+00:00
-- url     : https://prove2.me/theorems/5841717a-6e5e-58ba-8d58-146684673551
-- title:
--   Theorem 12 — linear-systems approach: queries and gates in terms of L̃₁, L̃₂ (corrected: µL̃₁ ↦ max{1, µL̃₁})
-- statement:
--   There are universal constants $C_0,\kappa>0$ such that for all $n,\mathrm{nanc}$, $t\ge0$, $\epsilon>0$, $a,b,c,d>0$ and known $\tilde L_1,\tilde L_2>0$, with $\mu=\max\{a,b\}$, $g=c\tilde L_2/\epsilon$, $\Lambda$ over $\{t,a,b,c,d,\epsilon,\tilde L_1,\tilde L_2,2^n,2^{\mathrm{nanc}}\}$, and $\Lambda_q$ over $\{t,a,b,c,d,\epsilon,\tilde L_1,\tilde L_2\}$, there is an oracle circuit that for every instance of Problem 1 with $\tilde L_1\ge\int_0^t\|e^{sY}\|ds+\frac dc\max_{s\in[0,t]}\|e^{sY}\|$ ($Y=A,B$) and $\tilde L_2\ge\sqrt{(\int_0^t\|e^{sA}\phi\|^2ds+\frac dc\|e^{tA}\phi\|^2)(\int_0^t\|e^{sB}\psi\|^2ds+\frac dc\|e^{tB}\psi\|^2)}$ estimates $\langle\phi|X(t)|\psi\rangle$ within $\epsilon$ with probability at least $2/3$, using at most $C_0g\max\{1,\mu\tilde L_1\}\ell(g)$ queries to each of $U_\phi,U_\psi$, at most $C_0g\max\{1,\mu\tilde L_1\}\ell(g)\ell(\mu tc^2\tilde L_2\tilde L_1/(d\epsilon))$ to each of $U_A,U_B$, at most $C_0\max\{1,g\}$ to each of $U_C,U_D$ (inverses included), at most $C_0g\max\{1,\mu\tilde L_1\}\ell(t\mu)^2\Lambda^\kappa(1+\mathrm{nanc})$ additional gates and at most $C_0g\max\{1,\mu\tilde L_1\}\ell(t\mu)\Lambda_q^\kappa$ queries in total.
--
--   Differences from the source:
--   - correction: µL̃₁ (can fall below 1) → max{1, µL̃₁}; reason: P2: at t = 0 the printed bound allows fewer than one query/gate, but estimating ⟨ϕ|D|ψ⟩ to ϵ < d needs Ω(d/ϵ) queries; identical for values ≥ 1, the paper's regime (M = ⌈tµ⌉ > 1)
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: log x, log log x → ℓ(x) = max{1, ln x} and ℓ(ℓ(x)); reason: R2: logarithms in complexity bounds are bounded below by 1
--   - reading: O(cL̃₂/ϵ) → C₀ · max{1, cL̃₂/ϵ}; reason: R13: O-notation is about large values; one query is unavoidable when the bound falls below 1
--   - reading: Õ(g) / 'polylogarithmic factors' → ≤ C₀ · g · Λ^κ with universal C₀, κ and Λ_q (queries) = ∑ₓ (ℓ(x) + ℓ(1/x)) over t, a, b, c, d, ϵ, L̃₁, L̃₂ and Λ (gates) over t, a, b, c, d, ϵ, L̃₁, L̃₂, 2ⁿ, 2^{nanc}; reason: R3: the hidden factors are polylogarithmic in the statement's parameters; the query bound carries no N or nanc dependence (p. 1: only the gate complexities contain poly(n) factors; Theorems 12-13 count queries independently of n), while the gate bound may carry poly(n, nanc)
--   - reading: gate counts that ignore the number of block-encoding ancilla qubits ('we will ignore the dependence on a', p. 17) → the gate bound carries a factor (1 + nanc); reason: R8b: the dropped ancilla dependence is at most linear (reflections on the ancilla register)
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
--   - encoding: a ≥ ‖A‖, b ≥ ‖B‖, c ≥ ‖C‖, d ≥ ‖D‖, unit ϕ, ψ → not stated separately: an exact block-encoding of A/a forces ‖A‖ ≤ a and U_ϕ|0⟩ = ϕ forces ‖ϕ‖ = 1; reason: each hypothesis is implied by the access hypothesis; same instances
--   - encoding: block-encodings using at most a ≥ 0 ancilla qubits → block-encodings with exactly nanc ancilla qubits, for every nanc ≥ 0; reason: every count is covered by its own nanc; the bounds are monotone in nanc
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Theorem 12, p. 23

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Theorem 12** (Cost of estimating a matrix entry in the time-independent setting (linear
systems approach); arXiv:2605.16195v1, p. 23). There are universal constants `C₀, κ` such that:
for all `n, nanc`, `t ≥ 0`, `ϵ > 0`, `a, b, c, d > 0` and known `L̃₁, L̃₂ > 0`, with
`µ = max{a, b}`, there is an oracle circuit that, for every instance of Problem 1 with
`L̃₁ ≥ max_{Y∈{A,B}} (∫₀ᵗ ds ‖e^{sY}‖ + (d/c) max_{s∈[0,t]} ‖e^{sY}‖)` and
`L̃₂ ≥ √((∫₀ᵗ ds ‖e^{sA}ϕ‖² + (d/c)‖e^{tA}ϕ‖²)(∫₀ᵗ ds ‖e^{sB}ψ‖² + (d/c)‖e^{tB}ψ‖²))`, estimates
`⟨ϕ|X(t)|ψ⟩` within additive error `ϵ` with probability at least `2/3`, using
`O(cL̃₂/ϵ × µL̃₁ × log(cL̃₂/ϵ))` queries to `U_ϕ, U_ψ` and inverses (each),
`O(cL̃₂/ϵ × µL̃₁ × log(cL̃₂/ϵ) × log(µtc²L̃₂L̃₁/(dϵ)))` queries to `U_A, U_B` and inverses (each),
`O(cL̃₂/ϵ)` queries to `U_C, U_D` and inverses (each), `Õ(cL̃₂/ϵ × µL̃₁ × log²(tµ))` additional
gates, and `Õ(cL̃₂/ϵ × µL̃₁ × log(tµ))` queries overall (`µL̃₁` read as `max{1, µL̃₁}`; `O(cL̃₂/ϵ)`
as `C₀ max{1, cL̃₂/ϵ}`; `log = ℓ`; `Õ` as `Λ^κ` over `t, a, b, c, d, ϵ, L̃₁, L̃₂, 2ⁿ, 2^{nanc}` for the gates and `Λ_q^κ` over
`t, a, b, c, d, ϵ, L̃₁, L̃₂` (no `n`, `nanc`) for the overall query count;
gate count with the factor `1 + nanc`). -/
theorem theorem_12 :
    ∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
      ∀ (n nanc : ℕ) (t ε a b c d L1 L2 : ℝ),
        0 ≤ t → 0 < ε → 0 < a → 0 < b → 0 < c → 0 < d → 0 < L1 → 0 < L2 →
        let μ := max a b
        let g := c * L2 / ε
        let Λq := polyLogArg [t, a, b, c, d, ε, L1, L2]
        let Λ := polyLogArg [t, a, b, c, d, ε, L1, L2, (2 : ℝ) ^ n, (2 : ℝ) ^ nanc]
        ∃ circ : OracleCircuit Orc (width n nanc) ℂ,
          (∀ j ∈ [Orc.phi, Orc.psi],
            (queries circ.gates j : ℝ) ≤ C₀ * g * max 1 (μ * L1) * ell g) ∧
          (∀ j ∈ [Orc.A, Orc.B],
            (queries circ.gates j : ℝ) ≤
              C₀ * g * max 1 (μ * L1) * ell g * ell (μ * t * c ^ 2 * L2 * L1 / (d * ε))) ∧
          (∀ j ∈ [Orc.C, Orc.D], (queries circ.gates j : ℝ) ≤ C₀ * max 1 g) ∧
          (gateCount circ.gates : ℝ) ≤
            C₀ * g * max 1 (μ * L1) * ell (t * μ) ^ 2 * Λ ^ κ * (1 + nanc) ∧
          (totalQueries circ.gates : ℝ) ≤ C₀ * g * max 1 (μ * L1) * ell (t * μ) * Λq ^ κ ∧
          ∀ (A B C D : Op n) (ϕ ψ : Bits n → ℂ) (O : ∀ j, Op (width n nanc j)),
            Access n nanc a b c d A B C D ϕ ψ O →
            intExpNorm A t + d / c * maxExpNorm A t ≤ L1 →
            intExpNorm B t + d / c * maxExpNorm B t ≤ L1 →
            Real.sqrt (((∫ s in (0 : ℝ)..t, vnorm (expT s A *ᵥ ϕ) ^ 2) +
                d / c * vnorm (expT t A *ᵥ ϕ) ^ 2) *
              ((∫ s in (0 : ℝ)..t, vnorm (expT s B *ᵥ ψ) ^ 2) +
                d / c * vnorm (expT t B *ᵥ ψ) ^ 2)) ≤ L2 →
            2 / 3 ≤ circ.prob O (fun z => ‖z - braket ϕ (solX A B C D t) ψ‖ ≤ ε) := by sorry

end MatDiffQ
