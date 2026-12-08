-- Prove2me | Theorems.hex_bb.hex_66.Thm_SutterCapApprox_lemma_2_5
-- name    : SutterCapApprox.lemma_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:36.216957+00:00
-- url     : https://prove2.me/theorems/bb660825-6fd8-5794-a4c6-6e86445baca1
-- title:
--   Lemma 2.5: under Assumption 2.4 the dual (6) has a minimizer in $\Lambda=\{\|\lambda\|_F\le M\log(\gamma^{-1}\vee e)\}$
-- statement:
--   Let $\rho_1,\dots,\rho_N$ be density matrices on $\mathbb C^M$ with $\gamma:=\min_x\min\operatorname{spec}\rho_x>0$ (Assumption 2.4), $s\ge0$, $S\ge0$ with $\{p\in\Delta_N:\langle p,s\rangle=S\}\neq\emptyset$. Then the dual program (6), $\min_{\lambda\in H^M}G(\lambda)+F(\lambda)$, is equivalent to $\min\{G(\lambda)+F(\lambda):\lambda\in\Lambda\}$ with $\Lambda=\{\lambda\in H^M:\|\lambda\|_F\le M\log(\gamma^{-1}\vee e)\}$: there is $\lambda^\star\in\Lambda$ with $F(\lambda^\star)+G(\lambda^\star)\le F(\lambda)+G(\lambda)$ for every $\lambda\in H^M$.
--
--   Differences from the source:
--   - encoding: '(6) is equivalent to min over Λ' → some λ⋆ ∈ Λ minimizes F + G over all of H^M; reason: this is the content of the equivalence (Appendix B: the constraint ‖λ‖ ≤ β is inactive)
--   - encoding: G (and G_ν) as maxima over {p ∈ Δ_N : ⟨p, s⟩ = S} → hypothesis that this set is nonempty; reason: only excludes budgets for which the printed objects are undefined (maximum over an empty set)
--   - encoding: F(λ) = max_{σ ∈ D(H)} H(σ) − tr σλ (7) → its closed form log tr 2^{−λ} (9); reason: the equality is derived on p. 4 from Lemma 2.1
--   - encoding: the alphabet {1, …, N} and dim H = M → hypotheses 1 ≤ N, 1 ≤ M; reason: the paper's alphabet and Hilbert space are nonempty (density operators exist only for M ≥ 1)
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Lemma 2.5, p. 5

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
open Matrix
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Lemma 2.5, arXiv:1407.8202v1, p. 5. Under Assumption 2.4 (`γ = min_x min spec ρ_x > 0`), the
dual program (6), `min_{λ ∈ H^M} G(λ) + F(λ)`, is equivalent to `min {G(λ) + F(λ) : λ ∈ Λ}` with
`Λ = {λ ∈ H^M : ‖λ‖_F ≤ M log(γ⁻¹ ∨ e)}`: some `λ⋆ ∈ Λ` minimizes `F + G` over all of `H^M`. -/
theorem lemma_2_5 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (ρ : Fin N → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ i, SuperaddPerm.IsDensity (ρ i))
    (hγ : 0 < gammaMin ρ)
    (s : Fin N → ℝ) (hs : ∀ i, 0 ≤ s i) (S : ℝ) (hS : 0 ≤ S) (hfeas : (feasEq s S).Nonempty) :
    ∃ lamStar ∈ LamBall M (lamRadius M (gammaMin ρ)),
      ∀ lam : Matrix (Fin M) (Fin M) ℂ, lam.IsHermitian →
        Fdual lamStar + Gdual ρ s S lamStar ≤ Fdual lam + Gdual ρ s S lam := by sorry

end SutterCapApprox
