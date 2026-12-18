-- Prove2me | Theorems.hex_9f.hex_38.Thm_MixedTomoReduction_lemma_6_2
-- name    : MixedTomoReduction.lemma_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:19.649377+00:00
-- url     : https://prove2.me/theorems/9f3852fe-fdf4-526b-abf8-490ce140beac
-- title:
--   Partial trace helper lemma: $\mathbf E_\lambda[\operatorname{tr}_{A_{k+1}\dots A_n,B_1\dots B_n}\tau_\lambda(\rho)]=\rho^{\otimes k}$
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state, let $\boldsymbol\lambda$ be the outcome of weak Schur sampling on $\rho^{\otimes n}$ and $\tau_{\boldsymbol\lambda}(\rho)$ the quasi-purified state of Figure 11 on $(\mathbb C^d\otimes\mathbb C^{\ell(\boldsymbol\lambda)})^{\otimes n}$. For every $1\le k\le n$,
--   $$\mathop{\mathbf E}_{\boldsymbol\lambda}\Big[\operatorname{tr}_{A_{k+1}\dots A_n,\,B_1\dots B_n}\big(\tau_{\boldsymbol\lambda}(\rho)\big)\Big]=\rho^{\otimes k}.$$
--
--   The reduced states of the quasi-purification are correct on average, which is all the moment computations of Theorems 6.3 and 6.4 need.
--
--   Differences from the source:
--   - generalization: the fixed Schur transforms U^d_Schur and U^ℓ_Schur → every SchurTransform d n and every family of SchurTransforms ℓ n; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 38, Lemma 6.2

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 6.2 (p. 38): `E_λ[tr_{A_{k+1}…Aₙ, B₁…Bₙ}(τ_λ(ρ))] = ρ^{⊗k}` for `1 ≤ k ≤ n`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_6_2 (d n : ℕ) (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n)
    (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    wssMean T ρ (fun L => marginal k (partialTrace n (tauState T Tℓ ρ L))) =
      tensorPower k ρ := by sorry

end MixedTomoReduction
