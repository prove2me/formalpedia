-- Prove2me | Theorems.hex_50.hex_c6.Thm_GaussConstCopies_theorem_6_7
-- name    : GaussConstCopies.theorem_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:59:50.953587+00:00
-- url     : https://prove2.me/theorems/50c69617-7f2a-566f-a9d9-81d9fc07b2bf
-- title:
--   Theorem 6.7 — bosonic four-copy robustness: $p(\psi)\ge1-\tau\Rightarrow F_{G_m}(\psi)^2\ge1-48\tau$
-- statement:
--   For every number of bosonic modes $m$, every pure state $\psi\in P(H_m)$ and every real $\tau$: if the four-copy test $P=U_{\pi/4}^{\otimes2}P_{0,24}U_{\pi/4}^{\dagger\otimes2}$ accepts $\psi^{\otimes4}$ with probability $p(\psi)\ge1-\tau$, then
--   $$F_{G_m}(\psi)^2\ \ge\ 1-48\tau,$$
--   where $G_m$ is the set of pure bosonic Gaussian states with arbitrary mean.
--
--   Differences from the source:
--   - encoding: bosonic H_m = L²(ℝ^m) ≅ F_∨(ℂ^m) → Fock model ℓ²(ℕ^m), ladder operators acting on coefficient functions; reason: the Hermite-basis unitary of p. 12; nothing is truncated
--   - encoding: G_m = {ψ ∝ D_r U_S|0⟩} (equivalently ψ(x) = exp(polynomial of degree 2)) → Gb m: unit ψ with (Σ_k (S_jk + i S_{m+j,k}) R_k + γ_j) ψ = 0 for all j, some S ∈ Sp(2m) and γ ∈ ℂ^m; reason: D_r U_S|0⟩ is the ray annihilated by the transformed annihilators D_r U_S a_j U_S† D_r†; as (S, r) range over Sp(2m) × ℝ^{2m} these are exactly the stated operators
--   - encoding: ker Λ for the closed operator Λ (domain: graph-norm closure of finite Fock combinations, p. 13) → kerLamB m = {Ψ ∈ ℓ²(ℕ^m × ℕ^m) : ΛΨ = 0 coefficientwise}; reason: Λ preserves total particle number; its closure is the direct sum of the finite sector blocks with maximal domain, whose kernel is exactly this set
--   - encoding: U_{π/4} of Eq. (6.1), (U_θΨ)(x, y) = Ψ(cos θ x + sin θ y, −sin θ x + cos θ y) → IsRot m (π/4) U: U(|α⟩⊗|β⟩) = |cos θ α − sin θ β⟩ ⊗ |sin θ α + cos θ β⟩ for all coherent α, β ∈ ℂ^m; reason: substituting the coherent wave functions into Eq. (6.1) gives this identity; coherent product states are total, so it determines U
--   - encoding: U^{⊗2}, P_{0,24} (P₀ on copies 2 and 4) and I ⊗ |0⟩⟨0| → the fields of BosonTests m, each characterized by its action on elementary tensors; reason: each identity determines the bounded operator uniquely, and the Hilbert-space tensor-product operator satisfies it
--   - encoding: pure states ψ ∈ P(H) → unit vectors ψ (‖ψ‖ = 1); reason: every quantity in the statement is invariant under a global phase, so it depends only on the ray
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Theorem 6.7, p. 16

import Definitions.hex_23.hex_f5.Def_GaussConstCopies_Boson

namespace GaussConstCopies

/-- **Theorem 6.7** (arXiv:2610.06794v2, Theorem 6.7, p. 16). For every number of bosonic modes
`m`, every pure state `ψ ∈ P(H_m)` and every `τ`: if the four-copy test
`P = U_{π/4}^{⊗2} P_{0,24} U_{π/4}^{†⊗2}` accepts `ψ^{⊗4}` with probability `p(ψ) ≥ 1 − τ`, then
`F_{G_m}(ψ)² ≥ 1 − 48τ` (`G_m` the pure Gaussian states with arbitrary mean). -/
theorem theorem_6_7 (m : ℕ) (D : BosonTests m) (ψ : FockB m) (hψ : ‖ψ‖ = 1) (τ : ℝ)
    (h : 1 - τ ≤ pFour D ψ) :
    1 - 48 * τ ≤ fid (Gb m) ψ ^ 2 := by sorry

end GaussConstCopies
