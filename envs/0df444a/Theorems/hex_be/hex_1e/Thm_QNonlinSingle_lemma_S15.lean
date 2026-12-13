-- Prove2me | Theorems.hex_be.hex_1e.Thm_QNonlinSingle_lemma_S15
-- name    : QNonlinSingle.lemma_S15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:23.825087+00:00
-- url     : https://prove2.me/theorems/be1e2378-282f-5338-b813-74adf4d3e567
-- title:
--   Lemma S15 — tr(Oρ^t)/tr(ρ^t) is η-close to ⟨ψ|O|ψ⟩ for t ≥ ⌈log_{1−µ/3}(µη/6)⌉
-- statement:
--   Let $\rho$ be as in (S88) with gap $\mu\in(0,1]$, $0<\eta<1$, $t$ an integer with $t\ge\lceil\log_{1-\mu/3}(\mu\eta/6)\rceil$ and $O$ an observable with $\|O\|\le1$. Then $|\operatorname{tr}(O\rho^t)/\operatorname{tr}(\rho^t)-\langle\psi|O|\psi\rangle|\le\eta$.
--
--   Differences from the source:
--
--   - encoding: n-qubit Hilbert space H, d = 2^n, computational basis {|b⟩} → matrices indexed by Fin (2^n) for every n : ℕ; reason: the basis labels 0..d−1 are Fin (2^n); same instances
--   - encoding: ρ = λ|ψ⟩⟨ψ| + Σ_{i≥2} λ_i|ψ_i⟩⟨ψ_i| with λ > λ₂ ≥ ⋯, λ − λ₂ ≥ µ (S88) → IsGappedState ρ λ ψ µ: ρψ = λψ, ⟨ψ|ψ⟩ = 1 and ⟨φ|ρ|φ⟩ ≤ (λ − µ)⟨φ|φ⟩ for every φ ⊥ ψ; reason: equivalent to λ_i ≤ λ − µ for every other eigenvalue; for d = 1 there is none
-- source:
--   arXiv:2605.09958v2, Lemma S15, SM p. 18 (PDF 28)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments
import Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
import Definitions.hex_8c.hex_9c.Def_QNonlinSingle_PCE
open MeasureTheory Matrix
open scoped ComplexOrder

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-- arXiv:2605.09958v2, Lemma S15, SM p. 18 (PDF 28): for a state as in (S88) with gap `µ`,
`0 < η < 1`, an integer `t ≥ ⌈log_{1−µ/3}(µη/6)⌉` and an observable with `‖O‖ ≤ 1`,
`|tr(Oρ^t)/tr(ρ^t) − ⟨ψ|O|ψ⟩| ≤ η`. -/
theorem lemma_S15 (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (lam : ℝ) (ψ : Fin (2 ^ n) → ℂ) (mu η : ℝ) (t : ℕ)
    (O : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hmu0 : 0 < mu) (hmu1 : mu ≤ 1) (hρ : IsGappedState ρ lam ψ mu)
    (hη0 : 0 < η) (hη1 : η < 1)
    (ht : ⌈Real.logb (1 - mu / 3) (mu * η / 6)⌉ ≤ (t : ℤ))
    (hO : O.IsHermitian) (hOn : opNorm O ≤ 1) :
    |obsMoment O ρ t / moment ρ t - expVal O ψ| ≤ η := by sorry

end QNonlinSingle
