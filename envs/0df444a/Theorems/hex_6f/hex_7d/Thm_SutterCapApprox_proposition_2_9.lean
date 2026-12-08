-- Prove2me | Theorems.hex_6f.hex_7d.Thm_SutterCapApprox_proposition_2_9
-- name    : SutterCapApprox.proposition_2_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:49.357459+00:00
-- url     : https://prove2.me/theorems/6f7dd4cc-1968-5222-a4b0-564760d813b0
-- title:
--   Proposition 2.9: $G_\nu$ is well defined, convex, $C^1$ on $\Lambda$ with $\nabla G_\nu=\sum_i\rho_ip_\nu(\lambda)_i$, $\frac1\nu$-Lipschitz
-- statement:
--   Under Assumption 2.4 and a feasible budget, for every $\nu>0$: $G_\nu(\lambda)$ of (11) is well defined (the maximum is attained at a unique $p_\nu(\lambda)\in\Delta_N$) and continuously differentiable at any $\lambda\in\Lambda$. Moreover, $G_\nu$ is convex on $H^M$ and its gradient $\nabla G_\nu(\lambda)=\sum_{i=1}^N\rho_i^\dagger p_\nu(\lambda)_i$ is Lipschitz continuous on $\Lambda$ with respect to the Frobenius norm with constant $1/\nu$.
--
--   Differences from the source:
--   - encoding: 'well defined' → the maximum in (11) is attained at exactly one p; reason: the paper's justification: unique optimizer of a strictly concave objective
--   - encoding: continuously differentiable at λ ∈ Λ with gradient ∇G_ν(λ) → G_ν(λ + h) = G_ν(λ) + ⟨∇G_ν(λ), h⟩_F + o(‖h‖_F) for h ∈ H^M, and λ ↦ ∇G_ν(λ) Frobenius-continuous at λ; reason: differentiability on the real space H^M with the Frobenius inner product, as used by Algorithm 1
--   - encoding: ρ_i† → ρ_i; reason: density matrices are Hermitian
--   - encoding: G_ν convex → ConvexOn ℝ on the Hermitian matrices; reason: H^M is the domain of G_ν
--   - encoding: G (and G_ν) as maxima over {p ∈ Δ_N : ⟨p, s⟩ = S} → hypothesis that this set is nonempty; reason: only excludes budgets for which the printed objects are undefined (maximum over an empty set)
--   - encoding: the alphabet {1, …, N} and dim H = M → hypotheses 1 ≤ N, 1 ≤ M; reason: the paper's alphabet and Hilbert space are nonempty (density operators exist only for M ≥ 1)
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Proposition 2.9, p. 6

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
open Matrix
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Proposition 2.9 (Lipschitz constant of `∇G_ν`), arXiv:1407.8202v1, p. 6. `G_ν(λ)` is well
defined (the maximum in (11) is attained at a unique `p_ν(λ)`) and continuously differentiable at
any `λ ∈ Λ`. Moreover, it is convex and its gradient `∇G_ν(λ) = ∑ᵢ ρᵢ† p_ν(λ)ᵢ` is Lipschitz
continuous with respect to the Frobenius norm with constant `1/ν`. -/
theorem proposition_2_9 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ i, SuperaddPerm.IsDensity (ρ i))
    (hγ : 0 < gammaMin ρ)
    (s : Fin N → ℝ) (hs : ∀ i, 0 ≤ s i) (S : ℝ) (hS : 0 ≤ S) (hfeas : (feasEq s S).Nonempty)
    (ν : ℝ) (hν : 0 < ν) :
    let Λ := LamBall M (lamRadius M (gammaMin ρ))
    (∀ lam ∈ Λ, ∃! p : Fin N → ℝ, IsSmoothMaximizer ρ s S ν lam p) ∧
    ConvexOn ℝ {A : Matrix (Fin M) (Fin M) ℂ | A.IsHermitian} (Gnu ρ s S ν) ∧
    (∀ lam ∈ Λ, HasFrobGradientAt (Gnu ρ s S ν) (gradGnu ρ s S ν lam) lam) ∧
    (∀ lam ∈ Λ, FrobContinuousAt (gradGnu ρ s S ν) lam) ∧
    (∀ lam ∈ Λ, ∀ lam' ∈ Λ,
      frobNorm (gradGnu ρ s S ν lam - gradGnu ρ s S ν lam') ≤ (1 / ν) * frobNorm (lam - lam')) := by sorry

end SutterCapApprox
