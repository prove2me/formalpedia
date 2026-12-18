-- Prove2me | Theorems.hex_c4.hex_5f.Thm_MixedTomoReduction_lemma_3_7
-- name    : MixedTomoReduction.lemma_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:19.279372+00:00
-- url     : https://prove2.me/theorems/c45f8987-de9a-5e93-9c7c-8035aa0382dc
-- title:
--   Average of $\rho|_\lambda$: weak Schur sampling does not perturb $\rho^{\otimes n}$
-- statement:
--   Let $\rho\in\mathbb C^{d\times d}$ be a mixed state and let $\boldsymbol\lambda$ be the outcome of weak Schur sampling on $\rho^{\otimes n}$, with post-measurement state $\rho|_{\boldsymbol\lambda}$. Then
--   $$\mathop{\mathbf E}_{\boldsymbol\lambda}[\rho|_{\boldsymbol\lambda}]=U^d_{\mathrm{Schur}}\cdot\rho^{\otimes n}\cdot(U^d_{\mathrm{Schur}})^\dagger .$$
--
--   Together with Lemma 3.6 this shows that quasi-purification keeps the correct reduced states on average (Lemma 6.2).
--
--   **Formalization Note** $\Pr[\boldsymbol\lambda=\lambda]=\operatorname{tr}(\Pi_\lambda U\rho^{\otimes n}U^\dagger)$, and $\rho|_\lambda$ is $0$ for an outcome with $s^d_\lambda(\rho)=0$, which has probability $0$.
--
--   Differences from the source:
--   - generalization: one fixed Schur transform U_Schur ([BCH05]) with Young's orthogonal basis on Sp_λ and the Gelfand–Tsetlin basis on V^d_λ → every SchurTransform: any unitary with U P(π)Q_d(M) U† = Σ_λ |λ⟩⟨λ| ⊗ κ_λ(π) ⊗ ν_λ(M) for all π and all M, κ_λ Young's orthogonal representation, any orthonormal basis of each V^d_λ indexed by the SSYTs; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 23, Lemma 3.7

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 3.7 (p. 23): `E_λ[ρ|λ] = U^d_Schur ρ^{⊗n} (U^d_Schur)†`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_3_7 (d n : ℕ) (T : SchurTransform d n) (ρ : Op (Fin d))
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    wssMean T ρ (fun L => postWSS T ρ L) = T.U * tensorPower n ρ * T.U.conjTranspose := by sorry

end MixedTomoReduction
