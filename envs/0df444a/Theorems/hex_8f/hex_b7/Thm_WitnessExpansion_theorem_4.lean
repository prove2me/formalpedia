-- Prove2me | Theorems.hex_8f.hex_b7.Thm_WitnessExpansion_theorem_4
-- name    : WitnessExpansion.theorem_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:52:26.950438+00:00
-- url     : https://prove2.me/theorems/8fb7e9e1-e106-5184-9d9e-7c6bcbf9e053
-- title:
--   Theorem 4 — WE 3-criterion with the Clifford group for odd-prime qudit magic
-- statement:
--   Let $q$ be an odd prime and $d=q^n$. For every $n$-qudit state $\rho$, $\|\rho\|^3_{\tilde A_{0_{2n}},\mathrm{Cl}_{n,q},3}=1-\frac3d+\frac3d\mathrm{Tr}(\rho^2)-d\sum_{u\in V}W_\rho(u)^3$ (45) with $W_\rho(u)=\frac1d\mathrm{Tr}(A_u\rho)$ (46); for every $\alpha\ge1$ the stabilizer threshold is $C_{\tilde A_{0_{2n}},\mathrm{Cl}_{n,q},\alpha}=(1-\frac1d)^{1/\alpha}$ (47); and for every pure state $\psi=|\psi\rangle\langle\psi|$, $\|\psi\|_{\tilde A_{0_{2n}},\mathrm{Cl}_{n,q},3}>C_{\tilde A_{0_{2n}},\mathrm{Cl}_{n,q},3}\iff\psi\notin\Sigma_{n,q}$ (48).
--
--   Differences from the source:
--   - encoding: n-qudit Hilbert space (C^q)^{⊗n}, q an odd prime → basis Fin n → ZMod q with [Fact q.Prime] and q ≠ 2; reason: relabelling of the computational basis
--   - encoding: Haar measure of Cl_{n,q} (a compact group containing all global phases) → haarProb (cliffordQ n q), the normalizer of the Heisenberg–Weyl set in U(d); reason: global phases do not change Tr(U†ÃUρ); the normalizer is closed
--   - encoding: WE α-norm ‖ρ‖^α = Tr(E_U[U^{†⊗α}W̃^{⊗α}U^{⊗α}]ρ^{⊗α}) (Eq. (9)) → weMoment = ∫ (Re Tr(U†W̃Uρ))^α dμ_G with a natural power; weNorm = weMoment^{1/α}; reason: Tr(A^{⊗α}B^{⊗α}) = Tr(AB)^α, so the values agree; the trace is real for Hermitian operators and the real part changes nothing
--   - encoding: real-order WE norm (∫_G Tr(U†W̃Uρ)^α dμ_G)^{1/α} (Eq. (8)) → weMomentR / weNormR with Real.rpow; base Re Tr(U†W̃Uρ) ≥ 0 for positive semidefinite seeds and states; reason: same quantity; Real.rpow is only applied to nonnegative bases
--   - encoding: identities for ‖ρ‖^α and C^α → stated for weMoment (= ‖ρ‖^α) and weThreshold^α (or weThresholdR), with sSup over the free set; reason: the free sets are nonempty sets of states on which the norms are bounded, so sSup is the true supremum and (sup x)^α = sup x^α for x ≥ 0
--   - encoding: W_ρ(u) = Tr(A_uρ)/d → real part of Tr(A_uρ)/d; reason: A_u is Hermitian, so the trace is real on states
-- source:
--   arXiv:2606.27105v1, Theorem 4, p. 9

import Mathlib
import Definitions.hex_d3.hex_62.Def_WitnessExpansion_Qudit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Theorem 4** (WE 3-criterion with Clifford group for odd-prime-dimensional qudit magic),
arXiv:2606.27105v1, p. 9. For `q` an odd prime and `d = q^n`: for every `n`-qudit state `ρ`,
`‖ρ‖³_{Ã_{0_{2n}},Cl_{n,q},3} = 1 − 3/d + (3/d)Tr(ρ²) − d Σ_{u∈V} W_ρ(u)³` (45) with
`W_ρ(u) = Tr(A_uρ)/d` (46); the stabilizer threshold is `C_{Ã_{0_{2n}},Cl_{n,q},α} = (1 − 1/d)^{1/α}`
for every `α ≥ 1` (47); and for every pure state `ψ = |ψ⟩⟨ψ|`,
`‖ψ‖_{Ã,Cl_{n,q},3} > C_{Ã,Cl_{n,q},3} ⇔ ψ ∉ Σ_{n,q}` (48). -/
theorem theorem_4 (n q : ℕ) [Fact (Nat.Prime q)] (hq : q ≠ 2) :
    (∀ ρ : Matrix (Qudits n q) (Qudits n q) ℂ, IsState ρ →
      weMoment (wignerSeed n q) (cliffordQ n q) 3 ρ =
        1 - 3 / (q : ℝ) ^ n + 3 / (q : ℝ) ^ n * (ρ ^ 2).trace.re -
          (q : ℝ) ^ n * ∑ u : PhaseSpace n q, wigner ρ u ^ 3) ∧
    (∀ α : ℝ, 1 ≤ α →
      weThresholdR (wignerSeed n q) (cliffordQ n q) α (stabQ n q) = (1 - 1 / (q : ℝ) ^ n) ^ α⁻¹) ∧
    (∀ ψ : Qudits n q → ℂ, IsUnitVec ψ →
      (weThreshold (wignerSeed n q) (cliffordQ n q) 3 (stabQ n q) <
          weNorm (wignerSeed n q) (cliffordQ n q) 3 (proj ψ) ↔ proj ψ ∉ stabPureQ n q)) := by sorry

end WitnessExpansion
