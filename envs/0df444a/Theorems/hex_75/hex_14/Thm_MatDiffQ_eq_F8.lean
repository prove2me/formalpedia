-- Prove2me | Theorems.hex_75.hex_14.Thm_MatDiffQ_eq_F8
-- name    : MatDiffQ.eq_F8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:30:15.371726+00:00
-- url     : https://prove2.me/theorems/75146038-76f2-5ead-a95e-5813f9fbe199
-- title:
--   Eq. (F8) — N_{Aξ} ≤ M + R and Õ((c/µ)(tµ+µd/c)²max{1,e^{tξ_A}}max{1,e^{tξ_B}}/ϵ) queries (corrected: tµ + µd/c ↦ max{1, ·})
-- statement:
--   (i) For $A$ with $\mathrm{lognorm}(A)\le\xi_A$, $A_\xi=A-\xi_A1$, $t\ge0$, all $M,R$ and unit $\phi$: $N_{A\xi}=\sum_{m<M}\|e^{tmA_\xi/M}\phi\|^2+R\|e^{tA_\xi}\phi\|^2\le M+R$. (ii) There are universal $C_0,\kappa$ such that for all public data ($n,\mathrm{nanc}$, $t\ge0$, $\epsilon>0$, $a,b,c,d>0$, known $\xi_A,\xi_B$), with $\mu=\max\{a,b\}$ and $\Lambda$ over $\{t,a,b,c,d,\epsilon\}$, there is an oracle circuit making at most $C_0\frac c\mu\max\{1,t\mu+\mu d/c\}^2\max\{1,e^{t\xi_A}\}\max\{1,e^{t\xi_B}\}\frac1\epsilon\Lambda^\kappa$ queries to $U_\phi,U_\psi,U_A,U_B,U_C,U_D$ and inverses that, for every instance of Problem 1 with $\mathrm{lognorm}(A)\le\xi_A$, $\mathrm{lognorm}(B)\le\xi_B$, estimates $\langle\phi|X(t)|\psi\rangle$ within $\epsilon$ with probability at least $2/3$.
--
--   Differences from the source:
--   - correction: tµ + µd/c (can fall below 1) → max{1, tµ + µd/c}; reason: P2: at t = 0 the printed bound allows fewer than one query/gate, but estimating ⟨ϕ|D|ψ⟩ to ϵ < d needs Ω(d/ϵ) queries; identical for values ≥ 1, the paper's regime (M = ⌈tµ⌉ > 1)
--   - reading: N_{Aξ} ∈ O(M + R) (F3) → N_{Aξ} ≤ M + R; reason: ‖e^{sA_ξ}‖ ≤ 1 for s ≥ 0, so the bound holds with constant 1
--   - generalization: M = ⌈tµ⌉, R ∈ O(µd/c) in (i) → every M, R and t ≥ 0; reason: the bound does not use the choice
--   - reading: Appendix F's 'scales like Õ(…)' (informal) → an oracle circuit with success probability ≥ 2/3 and the stated query bound; reason: R3, R4 (confidence as in Theorem 12)
--   - reading: O(·), Ω(·) → one universal constant fixed before every parameter (n, nanc, t, a, b, c, d, ϵ, ξ, M, R, …); reason: R1: the asymptotic statements are uniform in all parameters
--   - reading: Õ(g) / 'polylogarithmic factors' → ≤ C₀ · g · Λ^κ with universal C₀, κ and Λ = ∑ₓ (ℓ(x) + ℓ(1/x)) over t, a, b, c, d, ϵ; reason: R3: the hidden factors are polylogarithmic in the statement's parameters; (F8) counts queries, which carry no N or nanc dependence (p. 1; Theorem 12)
--   - reading: an unspecified quantum algorithm with queries to the oracles (and their inverses / controlled versions) → `OracleCircuit`: one- and two-qubit unitaries and oracle calls (forward, inverse or controlled, each counted as one query), started in |0…0⟩, measured in the computational basis with free classical post-processing; chosen from the public data before the instance and its oracles; reason: the paper uses the standard quantum query model without defining it (R5, R7); the circuit may not depend on the hidden matrices
--   - encoding: N×N complex matrices with N = 2ⁿ; block-encodings (⟨0|⊗1)U(|0⟩⊗1) with the ancilla register written first → operators on n-qubit labels `Bits n`; the ancillas of a block-encoding are its last wires (`topBlock`); reason: a fixed ordering of qubit registers; every source instance has exactly one counterpart
--   - encoding: a ≥ ‖A‖, b ≥ ‖B‖, c ≥ ‖C‖, d ≥ ‖D‖, unit ϕ, ψ → not stated separately: an exact block-encoding of A/a forces ‖A‖ ≤ a and U_ϕ|0⟩ = ϕ forces ‖ϕ‖ = 1; reason: each hypothesis is implied by the access hypothesis; same instances
--   - encoding: block-encodings using at most a ≥ 0 ancilla qubits → block-encodings with exactly nanc ancilla qubits, for every nanc ≥ 0; reason: every count is covered by its own nanc; the bounds are monotone in nanc
-- source:
--   Simon, Berry, Somma, Efficient quantum algorithm for linear matrix differential equations and applications to open quantum systems, arXiv:2605.16195v1, Eq. (F8) (preconditioned linear-systems bound), p. 55

import Mathlib
import Definitions.hex_68.hex_da.Def_MatDiffQ_Basic
import Definitions.hex_2e.hex_43.Def_MatDiffQ_Circuit

open scoped Matrix

namespace MatDiffQ

/-- **Eq. (F8)** (preconditioned linear-systems approach, Appendix F; arXiv:2605.16195v1,
pp. 55-56), **corrected: `tµ + µd/c` read as `max{1, tµ + µd/c}`**.
(i) (F3)-(F4): for `A_ξ = A − ξ_A 1` with `ξ_A ≥ log-norm(A)`, `t ≥ 0`, `M, R` and a unit
vector `ϕ`, `N_{Aξ} = ∑_{m<M} ‖e^{tmA_ξ/M}ϕ‖² + R‖e^{tA_ξ}ϕ‖² ≤ M + R` (likewise for `B`).
(ii) (F8): there are universal `C₀, κ` such that `⟨ϕ|X(t)|ψ⟩` can be estimated within additive
error `ϵ` with probability at least `2/3` using
`Õ((c/µ) × (tµ + µd/c) × max{1, e^{tξ_A}} × max{1, e^{tξ_B}}/ϵ × (tµ + µd/c))` queries to
`U_ϕ, U_ψ, U_A, U_B, U_C, U_D` and inverses (`µ = max{a, b}`; `Õ` as `Λ^κ` over
`t, a, b, c, d, ϵ`; the query count does not grow with `n`). -/
theorem eq_F8 :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (ξ t : ℝ) (M R : ℕ)
      (ϕ : ι → ℂ), LogNormLE A ξ → 0 ≤ t → vnorm ϕ = 1 →
      normHist (A - (ξ : ℂ) • 1) t M R ϕ ≤ M + R) ∧
    (∃ C₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧
      ∀ (n nanc : ℕ) (t ε a b c d ξA ξB : ℝ),
        0 ≤ t → 0 < ε → 0 < a → 0 < b → 0 < c → 0 < d →
        let μ := max a b
        let Λ := polyLogArg [t, a, b, c, d, ε]
        ∃ circ : OracleCircuit Orc (width n nanc) ℂ,
          (totalQueries circ.gates : ℝ) ≤
            C₀ * (c / μ) * max 1 (t * μ + μ * d / c) ^ 2 * max 1 (Real.exp (t * ξA)) *
              max 1 (Real.exp (t * ξB)) / ε * Λ ^ κ ∧
          ∀ (A B C D : Op n) (ϕ ψ : Bits n → ℂ) (O : ∀ j, Op (width n nanc j)),
            Access n nanc a b c d A B C D ϕ ψ O → LogNormLE A ξA → LogNormLE B ξB →
            2 / 3 ≤ circ.prob O (fun z => ‖z - braket ϕ (solX A B C D t) ψ‖ ≤ ε)) := by sorry

end MatDiffQ
