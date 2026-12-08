-- Prove2me | Theorems.hex_d5.hex_0b.Thm_DIQKDCollective_correlations_S_Q
-- name    : DIQKDCollective.correlations_S_Q
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:36.541197+00:00
-- url     : https://prove2.me/theorems/d50b8ca4-2d82-535e-acda-f33a535852b8
-- title:
--   Key rate — Bell-diagonal states with $\lambda_{\Phi^-}=\lambda_{\Psi^+}$ and the standard measurements give $S=2\sqrt2(1-2Q)$
-- statement:
--   Take the measurements $A_0=B_1=\sigma_z$, $B_2=\sigma_x$, $A_1=(\sigma_z+\sigma_x)/\sqrt2$ and $A_2=(\sigma_z-\sigma_x)/\sqrt2$.
--   1. For every Bell-diagonal state $\rho_\lambda$ with $\lambda_{\Phi^+}\ge\lambda_{\Psi^-}$ and $\lambda_{\Phi^-}=\lambda_{\Psi^+}$, the CHSH value $S$ and the QBER $Q=\mathrm{prob}(a_0\ne b_1)$ satisfy $S=2\sqrt2(1-2Q)$.
--   2. For every $p\in[0,1]$, the state $|\Phi^+\rangle$ after a depolarizing channel, $(1-p)|\Phi^+\rangle\langle\Phi^+|+p\,I/4$, is such a state. It equals $\rho_\lambda$ with $\lambda=(1-3p/4,\,p/4,\,p/4,\,p/4)$, which satisfies the hypotheses of 1.
--
--   Differences from the source:
--   - reading: "correlations satisfying S = 2√2(1 − 2Q), and which arise from … any Bell-diagonal ρAB such that λΦ+ ≥ λΨ− and λΦ− = λΨ+, when doing the measurements …" → the identity S = 2√2(1 − 2Q) for these states and measurements; reason: "arise from" means that these states and measurements produce such correlations
--   - reading: "the state |Φ+⟩ after going through a depolarizing channel, or through a phase-covariant cloner" → part 2: the depolarized state is ρ_λ with λ = (1 − 3p/4, p/4, p/4, p/4), which satisfies the hypotheses; the phase-covariant cloner is not formalized; reason: the paper never defines the cloner. Whenever its output has λΦ− = λΨ+ it is covered by part 1
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, Key rate, correlations S = 2√2(1 − 2Q) (pp. 3-4)

import Mathlib
import Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
import Definitions.hex_5a.hex_56.Def_DIQKDCollective_Qubit
import Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-- **Key rate, correlations `S = 2√2(1 − 2Q)`** (pp. 3–4). For every Bell-diagonal `ρ_λ` with
`λ_{Φ⁺} ≥ λ_{Ψ⁻}` and `λ_{Φ⁻} = λ_{Ψ⁺}` and the measurements `A₀ = B₁ = σz`, `B₂ = σx`,
`A₁ = (σz + σx)/√2`, `A₂ = (σz − σx)/√2`, the CHSH value and the QBER satisfy
`S = 2√2(1 − 2Q)`. In particular `|Φ⁺⟩` through a depolarizing channel,
`(1 − p)|Φ⁺⟩⟨Φ⁺| + p I/4` (`0 ≤ p ≤ 1`), is such a state. -/
theorem correlations_S_Q :
    let A₀ := ofObs σz
    let B₁ := ofObs σz
    let B₂ := ofObs σx
    let A₁ := ofObs ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (σz + σx))
    let A₂ := ofObs ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (σz - σx))
    (∀ lam : Fin 4 → ℝ, IsProb4 lam → lam 1 ≤ lam 0 → lam 2 = lam 3 →
      chsh (bellDiag lam) A₁ A₂ B₁ B₂ = 2 * Real.sqrt 2 * (1 - 2 * qber (bellDiag lam) A₀ B₁)) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      let lamDep : Fin 4 → ℝ := ![1 - 3 * p / 4, p / 4, p / 4, p / 4]
      IsProb4 lamDep ∧ lamDep 1 ≤ lamDep 0 ∧ lamDep 2 = lamDep 3 ∧
      bellDiag lamDep = (((1 - p : ℝ)) : ℂ) • proj (bellVec 0) + (((p / 4 : ℝ)) : ℂ) • 1) := by sorry

end DIQKDCollective
