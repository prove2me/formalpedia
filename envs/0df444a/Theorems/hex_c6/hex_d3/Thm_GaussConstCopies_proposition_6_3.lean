-- Prove2me | Theorems.hex_c6.hex_d3.Thm_GaussConstCopies_proposition_6_3
-- name    : GaussConstCopies.proposition_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:52.678483+00:00
-- url     : https://prove2.me/theorems/c6d3c979-e1f5-5310-b9d9-587cb9159a43
-- title:
--   Proposition 6.3 — $\psi\in G_m\iff p(\psi)=1$ (four-copy test) and $\psi\in C_m\iff q(\psi)=1$
-- statement:
--   Let $m$ be any number of bosonic modes and $U=U_{\pi/4}$ the beam splitter of Eq. (6.1). Let $P=U^{\otimes2}P_{0,24}U^{\dagger\otimes2}$ be the four-copy test and $Q=U(I\otimes|0\rangle\langle0|)U^\dagger$ the two-copy coherent-state test. For every pure state $\psi\in H_m$:
--
--   - $\psi$ is a Gaussian state (arbitrary mean, $\psi\in G_m$) iff $p(\psi)=\langle\psi^{\otimes4},P\psi^{\otimes4}\rangle=1$;
--   - $\psi$ is a coherent state ($\psi\in C_m$) iff $q(\psi)=\langle\psi^{\otimes2},Q\psi^{\otimes2}\rangle=1$.
--
--   Differences from the source:
--   - encoding: bosonic H_m = L²(ℝ^m) ≅ F_∨(ℂ^m) → Fock model ℓ²(ℕ^m), ladder operators acting on coefficient functions; reason: the Hermite-basis unitary of p. 12; nothing is truncated
--   - encoding: G_m = {ψ ∝ D_r U_S|0⟩} (equivalently ψ(x) = exp(polynomial of degree 2)) → Gb m: unit ψ with (Σ_k (S_jk + i S_{m+j,k}) R_k + γ_j) ψ = 0 for all j, some S ∈ Sp(2m) and γ ∈ ℂ^m; reason: D_r U_S|0⟩ is the ray annihilated by the transformed annihilators D_r U_S a_j U_S† D_r†; as (S, r) range over Sp(2m) × ℝ^{2m} these are exactly the stated operators
--   - encoding: C_m = {D_r|0⟩} → Coh m: e^{iθ} times the coefficients ∏_j e^{−|α_j|²/2} α_j^{n_j}/√(n_j!), α ∈ ℂ^m; reason: the Fock coefficients of the coherent states, with the global phases a pure state carries
--   - encoding: ker Λ for the closed operator Λ (domain: graph-norm closure of finite Fock combinations, p. 13) → kerLamB m = {Ψ ∈ ℓ²(ℕ^m × ℕ^m) : ΛΨ = 0 coefficientwise}; reason: Λ preserves total particle number; its closure is the direct sum of the finite sector blocks with maximal domain, whose kernel is exactly this set
--   - encoding: U_{π/4} of Eq. (6.1), (U_θΨ)(x, y) = Ψ(cos θ x + sin θ y, −sin θ x + cos θ y) → IsRot m (π/4) U: U(|α⟩⊗|β⟩) = |cos θ α − sin θ β⟩ ⊗ |sin θ α + cos θ β⟩ for all coherent α, β ∈ ℂ^m; reason: substituting the coherent wave functions into Eq. (6.1) gives this identity; coherent product states are total, so it determines U
--   - encoding: U^{⊗2}, P_{0,24} (P₀ on copies 2 and 4) and I ⊗ |0⟩⟨0| → the fields of BosonTests m, each characterized by its action on elementary tensors; reason: each identity determines the bounded operator uniquely, and the Hilbert-space tensor-product operator satisfies it
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Proposition 6.3, p. 14

import Definitions.hex_23.hex_f5.Def_GaussConstCopies_Boson

namespace GaussConstCopies

/-- **Proposition 6.3** (arXiv:2610.06794v2, Proposition 6.3, pp. 14-15). For every number of
bosonic modes `m` and every pure state `ψ ∈ H_m`: `ψ` is a Gaussian state (`ψ ∈ G_m`, arbitrary
mean) iff the four-copy test accepts with certainty, `p(ψ) = 1`; and `ψ` is a coherent state
(`ψ ∈ C_m`) iff the two-copy test `Q` accepts with certainty, `q(ψ) = 1`. -/
theorem proposition_6_3 (m : ℕ) (D : BosonTests m) (ψ : FockB m) (hψ : ‖ψ‖ = 1) :
    (ψ ∈ Gb m ↔ pFour D ψ = 1) ∧ (ψ ∈ Coh m ↔ qCoh D ψ = 1) := by sorry

end GaussConstCopies
