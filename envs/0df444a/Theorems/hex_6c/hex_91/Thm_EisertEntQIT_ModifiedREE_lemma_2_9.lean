-- Prove2me | Theorems.hex_6c.hex_91.Thm_EisertEntQIT_ModifiedREE_lemma_2_9
-- name    : EisertEntQIT.ModifiedREE.lemma_2_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:06:38.277404+00:00
-- url     : https://prove2.me/theorems/6c918017-36f6-51d1-90a0-9a13ef6d374f
-- title:
--   Lemma 2.9 — the separable state closest to $\sigma^{(1)}\otimes\sigma^{(2)}$ (first argument) can be taken a product $\rho^{(1)}\otimes\rho^{(2)}$ of separable states
-- statement:
--   Let $\mathcal H=\mathcal H^{(1)}\otimes\mathcal H^{(2)}$ with $\mathcal H^{(i)}=\mathcal H_A^{(i)}\otimes\mathcal H_B^{(i)}$ finite-dimensional, $\mathcal D(\mathcal H)$ the states separable with respect to $(\mathcal H_A^{(1)}\otimes\mathcal H_A^{(2)}):(\mathcal H_B^{(1)}\otimes\mathcal H_B^{(2)})$, and $\mathcal C\subset\mathcal D(\mathcal H)$ the set of all states $\rho^{(1)}\otimes\rho^{(2)}$ with $\rho^{(1)}\in\mathcal D(\mathcal H^{(1)})$ and $\rho^{(2)}\in\mathcal D(\mathcal H^{(2)})$. Then for all states $\sigma^{(1)}\in\mathcal S(\mathcal H^{(1)})$ and $\sigma^{(2)}\in\mathcal S(\mathcal H^{(2)})$
--   $$\min_{\rho\in\mathcal D(\mathcal H)}S(\rho\|\sigma^{(1)}\otimes\sigma^{(2)})=\min_{\rho\in\mathcal C}S(\rho\|\sigma^{(1)}\otimes\sigma^{(2)}),\qquad(2.54)$$
--   and the minimum over $\mathcal D(\mathcal H)$ is attained at a state of $\mathcal C$.
--
--   Differences from the source:
--   - encoding: S(σ‖ρ) = tr[σ(log₂σ − log₂ρ)], +∞ when supp σ ⊄ supp ρ → the published WildeQIT.QMemory.qRelEntropy σ ρ (base 2, EReal, ⊤ unless ker ρ ⊆ ker σ); reason: same functional on states; the +∞ convention is the one the book uses for E_1 (p. 33)
--   - reading: "Let H = ℂ^N ⊗ ℂ^N and let C be the subset of D(H) of all states ρ^(1) ⊗ ρ^(2), ρ^(1) ∈ D(H^(1)), ρ^(2) ∈ D(H^(2))" → H = H^(1) ⊗ H^(2) with H^(i) = H_A^(i) ⊗ H_B^(i) on arbitrary finite index types; D(H) separable across (A^(1)A^(2)) : (B^(1)B^(2)), D(H^(i)) across A^(i) : B^(i); reason: the lemma refers to D(H^(1)), D(H^(2)), so each factor is bipartite; this is the structure in which it is used for Proposition 2.8 (Fig. 2.1)
--   - encoding: min over D(H) = min over C (2.54) → equality of the two EReal infima, plus a clause: some ρ^(1) ⊗ ρ^(2) ∈ C attains the infimum over D(H); reason: "min" asserts attainment; the clause gives that both minima exist and agree, as the proof concludes ("the state ρ ∈ D(H) which minimizes … can always be taken out of the smaller subset C")
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 2.9, p. 32

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_5f.hex_dd.Def_EisertEntQIT_ModifiedREE_Basic

namespace EisertEntQIT.ModifiedREE

open WildeQIT WildeQIT.QMemory

/-- **Lemma 2.9** (Eisert, *Entanglement in Quantum Information Theory*,
arXiv:quant-ph/0610253v1, Lemma 2.9, p. 32, PDF 42): "Let `H = ℂ^N ⊗ ℂ^N` and let `C` be the
(compact and convex) subset of `D(H)` of all states which can be written in the form `ρ^{(1)} ⊗ ρ^{(2)}`,
where `ρ^{(1)} ∈ D(H^{(1)})` and `ρ^{(2)} ∈ D(H^{(2)})`. Then
`min_{ρ ∈ D(H)} S(ρ‖σ^{(1)} ⊗ σ^{(2)}) = min_{ρ ∈ C} S(ρ‖σ^{(1)} ⊗ σ^{(2)})` (2.54) for all
`σ^{(1)} ∈ S(H^{(1)})` and `σ^{(2)} ∈ S(H^{(2)})`."

`H = H^{(1)} ⊗ H^{(2)}` with `H^{(i)} = H_A^{(i)} ⊗ H_B^{(i)}`; `D(H)` is separable across
`(A^{(1)}A^{(2)}) : (B^{(1)}B^{(2)})`, `D(H^{(i)})` across `A^{(i)} : B^{(i)}`. Both conclusions are
stated: the two infima agree, and the minimum over `D(H)` is attained at a state of `C`. -/
theorem lemma_2_9 {a₁ b₁ a₂ b₂ : Type} [Fintype a₁] [DecidableEq a₁] [Fintype b₁]
    [DecidableEq b₁] [Fintype a₂] [DecidableEq a₂] [Fintype b₂] [DecidableEq b₂]
    (σ₁ : Matrix (a₁ × b₁) (a₁ × b₁) ℂ) (σ₂ : Matrix (a₂ × b₂) (a₂ × b₂) ℂ)
    (hσ₁ : IsDensityOperator σ₁) (hσ₂ : IsDensityOperator σ₂) :
    (⨅ ρ ∈ {ρ : Matrix ((a₁ × a₂) × (b₁ × b₂)) ((a₁ × a₂) × (b₁ × b₂)) ℂ | EisertEntQIT.Negativity.IsSeparable ρ},
        qRelEntropy ρ (tensorAcross σ₁ σ₂)) =
      (⨅ ρ ∈ {ρ : Matrix ((a₁ × a₂) × (b₁ × b₂)) ((a₁ × a₂) × (b₁ × b₂)) ℂ |
          ∃ ρ₁ ρ₂, EisertEntQIT.Negativity.IsSeparable ρ₁ ∧ EisertEntQIT.Negativity.IsSeparable ρ₂ ∧ ρ = tensorAcross ρ₁ ρ₂},
        qRelEntropy ρ (tensorAcross σ₁ σ₂)) ∧
    ∃ (ρ₁ : Matrix (a₁ × b₁) (a₁ × b₁) ℂ) (ρ₂ : Matrix (a₂ × b₂) (a₂ × b₂) ℂ),
      EisertEntQIT.Negativity.IsSeparable ρ₁ ∧ EisertEntQIT.Negativity.IsSeparable ρ₂ ∧
        qRelEntropy (tensorAcross ρ₁ ρ₂) (tensorAcross σ₁ σ₂) =
          ⨅ ρ ∈ {ρ : Matrix ((a₁ × a₂) × (b₁ × b₂)) ((a₁ × a₂) × (b₁ × b₂)) ℂ | EisertEntQIT.Negativity.IsSeparable ρ},
            qRelEntropy ρ (tensorAcross σ₁ σ₂) := by sorry

end EisertEntQIT.ModifiedREE
