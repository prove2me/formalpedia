-- Prove2me | Theorems.hex_c3.hex_b2.Thm_GaussConstCopies_theorem_6_5
-- name    : GaussConstCopies.theorem_6_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:40.820485+00:00
-- url     : https://prove2.me/theorems/c3b2c7b8-6bad-5beb-845f-71b8be21d2c7
-- title:
--   Theorem 6.5 — coherent-state test: $q(\psi)\ge1-\tau\Rightarrow F_{C_m}(\psi)^2\ge1-4\tau$
-- statement:
--   For every number of bosonic modes $m$, every pure state $\psi\in P(H_m)$ and every real $\tau$: if the coherent-state test $Q=U_{\pi/4}(I\otimes|0\rangle\langle0|)U_{\pi/4}^\dagger$ accepts with probability $q(\psi)\ge1-\tau$, then
--   $$F_{C_m}(\psi)^2=\Big(\sup_{\phi\in C_m}|\langle\phi|\psi\rangle|\Big)^2\ \ge\ 1-4\tau .$$
--
--   Differences from the source:
--   - encoding: bosonic H_m = L²(ℝ^m) ≅ F_∨(ℂ^m) → Fock model ℓ²(ℕ^m), ladder operators acting on coefficient functions; reason: the Hermite-basis unitary of p. 12; nothing is truncated
--   - encoding: C_m = {D_r|0⟩} → Coh m: e^{iθ} times the coefficients ∏_j e^{−|α_j|²/2} α_j^{n_j}/√(n_j!), α ∈ ℂ^m; reason: the Fock coefficients of the coherent states, with the global phases a pure state carries
--   - encoding: U_{π/4} of Eq. (6.1), (U_θΨ)(x, y) = Ψ(cos θ x + sin θ y, −sin θ x + cos θ y) → IsRot m (π/4) U: U(|α⟩⊗|β⟩) = |cos θ α − sin θ β⟩ ⊗ |sin θ α + cos θ β⟩ for all coherent α, β ∈ ℂ^m; reason: substituting the coherent wave functions into Eq. (6.1) gives this identity; coherent product states are total, so it determines U
--   - encoding: U^{⊗2}, P_{0,24} (P₀ on copies 2 and 4) and I ⊗ |0⟩⟨0| → the fields of BosonTests m, each characterized by its action on elementary tensors; reason: each identity determines the bounded operator uniquely, and the Hilbert-space tensor-product operator satisfies it
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Theorem 6.5, p. 16

import Definitions.hex_23.hex_f5.Def_GaussConstCopies_Boson

namespace GaussConstCopies

/-- **Theorem 6.5** (arXiv:2610.06794v2, Theorem 6.5, p. 16). For every number of bosonic modes
`m`, every pure state `ψ ∈ P(H_m)` and every `τ`: if the coherent-state test accepts with
`q(ψ) ≥ 1 − τ`, then `F_{C_m}(ψ)² ≥ 1 − 4τ`. -/
theorem theorem_6_5 (m : ℕ) (D : BosonTests m) (ψ : FockB m) (hψ : ‖ψ‖ = 1) (τ : ℝ)
    (h : 1 - τ ≤ qCoh D ψ) :
    1 - 4 * τ ≤ fid (Coh m) ψ ^ 2 := by sorry

end GaussConstCopies
