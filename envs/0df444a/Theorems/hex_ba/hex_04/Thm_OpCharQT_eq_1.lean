-- Prove2me | Theorems.hex_ba.hex_04.Thm_OpCharQT_eq_1
-- name    : OpCharQT.eq_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:41.837949+00:00
-- url     : https://prove2.me/theorems/ba0430fc-3f49-5a36-ab11-8c36a292622e
-- title:
--   Eq. (1): the quantum realization gives $C^{(r)}_\mu=K_\mu M^{(r)}$ with outcome probabilities $1/4$
-- statement:
--   Consider the quantum realization of the qubit group generator experiment: two Bell pairs $|\Phi^+\rangle_{12}|\Phi^+\rangle_{34}$, Alice measuring $A_\nu$ on qubit 1 and Bob $B_\alpha$ on qubit 4 ($A_0=\sigma_x$, $A_1=\sigma_y$, $A_2=\sigma_z$, $A_3=\mathbb 1$, likewise for $B$), and Erwin measuring qubits 2, 3 in the basis $\{(\sigma_\mu\xi_r^\dagger\otimes\mathbb 1)|\Phi^+\rangle\}_\mu$ with $\xi_0=\mathbb 1$, $\xi_1=e^{i\theta\sigma_z/2}$, $\xi_2=e^{i\theta\sigma_x/2}$. Writing $\Pi_{r,\mu}$ for Erwin's projector, for every $\theta\in\mathbb R$, $r\in\mathbb Z_3$, $\mu\in\mathbb Z_2^2$ and $\nu,\alpha$,
--   $$\langle\Phi^+_{12}\Phi^+_{34}|\,A_\nu\otimes\Pi_{r,\mu}\otimes B_\alpha\,|\Phi^+_{12}\Phi^+_{34}\rangle=\tfrac14\,(K_\mu M^{(r)})_{\nu\alpha}.$$
--   For $\nu=\alpha=3$ this says that each outcome $\mu$ has probability $1/4$; dividing by it, the correlation matrix conditioned on $(r,\mu)$ is $C^{(r)}_\mu=K_\mu M^{(r)}$.
--
--   This identity defines the target correlations of the teleportation hierarchy and shows that Condition 1 is met by quantum theory.
--
--   Differences from the source:
--   - generalization: θ ∈ (0, π/4] fixed for the experiment → every real θ; reason: the identity does not use the range of θ; the paper's θ is a special case
--   - reading: ξ_r fixed in the main text only through the rotation ξ_r(·)ξ_r† implements on the Bloch sphere → ξ₁ = e^{iθσz/2}, ξ₂ = e^{iθσx/2} as in App. IX A; reason: App. IX A fixes these unitaries; a numerical check (θ = 0.37) confirms Eq. (1) for them and shows it fails for e^{−iθσz/2}
--   - reading: App. IX A orders the observables A_µ = σ_µ with σ₀₀ = 1 first → main-text order σx, σy, σz, 1 (unit last); reason: Eq. (1) and the matrices K_µ, M^(r) are written in the main-text order
--   - encoding: "with probability 1/4 we get" the conditional matrix C^(r)_µ → the joint expectation equals (1/4)(K_µ M^(r))_να; reason: the (3,3) entry is the probability; dividing by it gives the conditional matrix, so the two contain the same information
--   - encoding: e^{iθσ/2} → cos(θ/2)·1 + i sin(θ/2)·σ; reason: σ² = 1 for every Pauli matrix σ
-- source:
--   Dmello, Xu, Renou, Gross, An operational characterization of finite-dimensional quantum theory, arXiv:2610.03694v2, Eq. (1) (quantum realization correlations, derived in Appendix IX A), p. 3

import Mathlib
import Definitions.hex_2e.hex_f1.Def_OpCharQT_Basic
import Definitions.hex_4c.hex_05.Def_OpCharQT_QubitRealization

set_option autoImplicit false

namespace OpCharQT

/-- Eq. (1) (arXiv:2610.03694v2, p. 3; derivation App. IX A, pp. 16–17). In the quantum
realization (two Bell pairs, Alice measuring `A_ν`, Bob `B_α` in the order `σx, σy, σz, 1`, Erwin
measuring the basis `{(σ_μ ξ_r† ⊗ 1)|Φ⁺⟩}` with `ξ₁ = e^{iθσz/2}`, `ξ₂ = e^{iθσx/2}`), the joint
expectation `⟨A_ν ⊗ Π_{r,μ} ⊗ B_α⟩` equals `(1/4)(K_μ M⁽ʳ⁾)_{να}`: each outcome `μ` has
probability `1/4` (the entry `ν = α = 3`) and the conditional correlation matrix is
`C⁽ʳ⁾_μ = K_μ M⁽ʳ⁾`. Stated for every real `θ`. -/
theorem eq_1 (θ : ℝ) (r : Fin 3) (μ : Z22) (ν α : Fin 4) :
    qubitExpect θ r μ (qubitObs ν) (qubitObs α) = (((1 / 4 : ℝ) * C θ r μ ν α : ℝ) : ℂ) := by sorry

end OpCharQT
