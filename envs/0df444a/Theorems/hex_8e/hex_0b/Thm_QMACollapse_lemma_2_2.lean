-- Prove2me | Theorems.hex_8e.hex_0b.Thm_QMACollapse_lemma_2_2
-- name    : QMACollapse.lemma_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:14.073596+00:00
-- url     : https://prove2.me/theorems/8e0bdc83-ca9a-573f-8def-39b6083c8336
-- title:
--   Lemma 2.2: a uniformly random claw state reveals (x₀, x₁) with probability at most 2^{1−n}
-- statement:
--   Sample $x_0,x_1\in\{0,1\}^n$ uniformly and give $\rho_{x_0,x_1}=|\psi_{x_0,x_1}\rangle\langle\psi_{x_0,x_1}|$, $|\psi_{x_0,x_1}\rangle=(|0,x_0\rangle+|1,x_1\rangle)/\sqrt2$, to an adversary that holds an auxiliary register $A$ in a state $\sigma$ independent of $(x_0,x_1)$ and measures the claw register and $A$ with any POVM $\{M_{x_0^*,x_1^*}\}$ to output $(x_0^*,x_1^*)$. Then
--   $$\frac1{2^{2n}}\sum_{x_0,x_1}\mathrm{Tr}\big(M_{x_0,x_1}(\rho_{x_0,x_1}\otimes\sigma)\big)\le2^{1-n}.$$
--
--   Differences from the source:
--   - encoding: any adversary (auxiliary state purified, |α⟩) → any density matrix σ on any number of auxiliary qubits and any POVM on claw ⊗ auxiliary register; reason: a mixed σ is a purification's marginal; same adversaries
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, Lemma 2.2, p. 9

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

namespace QMACollapse

/-- **Lemma 2.2** (p. 9). Sample `x₀, x₁ ∈ {0,1}^n` uniformly and give the claw state
`ρ_{x₀,x₁}` to an adversary, which holds an auxiliary register `A` in a state `σ` independent of
`(x₀, x₁)` and measures `CA` with a POVM `{M_{x₀*,x₁*}}` to output its guess. The probability that
the guess is `(x₀, x₁)` is at most `2^{1−n}`, for every adversary (no computational bound). -/
theorem lemma_2_2 (n a : ℕ) (σ : Matrix (Basis a) (Basis a) ℂ) (hσ : IsDensity σ)
    (M : Basis n × Basis n → Matrix (Basis (1 + n + a)) (Basis (1 + n + a)) ℂ) (hM : IsPOVM M) :
    ((2 : ℝ) ^ (2 * n))⁻¹ * ∑ x : Basis n × Basis n,
        ((M x * tensorDM (clawDM x.1 x.2) σ).trace).re ≤ (2 : ℝ) ^ ((1 : ℤ) - n) := by sorry

end QMACollapse
