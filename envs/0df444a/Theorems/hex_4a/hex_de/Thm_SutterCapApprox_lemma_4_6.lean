-- Prove2me | Theorems.hex_4a.hex_de.Thm_SutterCapApprox_lemma_4_6
-- name    : SutterCapApprox.lemma_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:02.554796+00:00
-- url     : https://prove2.me/theorems/4adee235-03a8-5522-9cce-3e9be72712d3
-- title:
--   Lemma 4.6: $f_\lambda(x)=\operatorname{tr}[\Phi(E(x))\lambda]-H(\Phi(E(x)))$ is $L_{N,M}$-Lipschitz in $\ell^1$ uniformly in $\lambda\in\Lambda$
-- statement:
--   Let $N\ge2$, $M\ge1$ and $\Phi:M_N(\mathbb C)\to M_M(\mathbb C)$ a quantum channel satisfying Assumption 4.2, $\gamma_M=\min_{\rho\in D(H_A)}\min\operatorname{spec}\Phi(\rho)>0$, with $\Lambda=\{\lambda\in H^M:\|\lambda\|_F\le M\log(\gamma_M^{-1}\vee e)\}$ and $E$ the universal encoder of Remark 4.1. The function $f_{\lambda,M}(x):=\operatorname{tr}[\Phi(E(x))\lambda]-H(\Phi(E(x)))$, $x\in R$, is Lipschitz continuous uniformly in $\lambda\in\Lambda$ with respect to the $\ell^1$-norm with constant $L_{N,M}=2N\sqrt N\big(M\log(\frac1{\gamma_M}\vee e)+\sqrt M\log(\frac1{\gamma_Me}\vee e)\big)$.
--
--   Differences from the source:
--   - encoding: a family {Φ}_{N,M} of channels B(H_A) → B(H_B), N = dim H_A, M = dim H_B → one linear CPTP map Φ : M_N(ℂ) → M_M(ℂ) (WildeQIT.EntBreaking.IsQuantumChannel) for every N ≥ 2, M ≥ 1; reason: the claim is made for each member of the family; N ≥ 2 is needed for the encoder of Remark 4.1
--   - encoding: γ_M = min_{ρ ∈ D(H_A)} min spec Φ(ρ) → real infimum over density matrices; reason: the set of density matrices is compact and the map continuous, so the infimum is the minimum
--   - encoding: R ⊂ ℝ^{2N−2} with coordinates (θ₁, …, θ_{N−1}, φ₁, …, φ_{N−1}) → ℝ^{N−1} × ℝ^{N−1} (θ, φ), 0-based indices, product Lebesgue measure; reason: same space, measure and ℓ¹ norm
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma 4.6, p. 19

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous
import Definitions.hex_95.hex_ae.Def_SutterCapApprox_HolevoEncoder
open Matrix MeasureTheory ProbabilityTheory
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Lemma 4.6, arXiv:1407.8202v1, p. 19. Let `Φ` be a channel satisfying Assumption 4.2
(`γ_M = min_{ρ ∈ D(H_A)} min spec Φ(ρ) > 0`). The function
`f_{λ,M}(x) := tr[Φ(E(x)) λ] − H(Φ(E(x)))`, `x ∈ R`, is Lipschitz continuous uniformly in `λ ∈ Λ`
with respect to the `ℓ¹`-norm with constant
`L_{N,M} = 2N√N (M log(1/γ_M ∨ e) + √M log(1/(γ_M e) ∨ e))`. -/
theorem lemma_4_6 {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M)
    (Φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin M) (Fin M) ℂ)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (hγ : 0 < gammaM Φ) :
    ∀ lam ∈ LamBall M (lamRadius M (gammaM Φ)), ∀ x1 ∈ encR N, ∀ x2 ∈ encR N,
      |fLam Φ lam x1 - fLam Φ lam x2| ≤ lipNM N M (gammaM Φ) * l1P (x1 - x2) := by sorry

end SutterCapApprox
