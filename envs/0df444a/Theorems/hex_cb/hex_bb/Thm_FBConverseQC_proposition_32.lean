-- Prove2me | Theorems.hex_cb.hex_bb.Thm_FBConverseQC_proposition_32
-- name    : FBConverseQC.proposition_32
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:42.186693+00:00
-- url     : https://prove2.me/theorems/cbbb4893-abcf-543e-89cf-b06014ea2842
-- title:
--   Proposition 32 (corrected: $\gamma=(\epsilon-\alpha_\ell)/(\alpha_{\ell+1}-\alpha_\ell)$, any admissible $\ell$): $\beta_\epsilon$ of two binary i.i.d. laws
-- statement:
--   Let $0\le\lambda\le\mu\le1$, $n\in\mathbb N$, $\alpha_\ell=\sum_{j=0}^{\ell-1}\binom nj\mu^j(1-\mu)^{n-j}$ and $\beta_\ell=\sum_{j=\ell}^{n}\binom nj\lambda^j(1-\lambda)^{n-j}$. For every real $\epsilon$ and $\ell\in\mathbb N$ with $\alpha_\ell\le\epsilon\le\alpha_{\ell+1}$ and $\alpha_\ell<\alpha_{\ell+1}$ (which force $\epsilon\in[0,1]$ and $\ell\le n$), with $\gamma=(\epsilon-\alpha_\ell)/(\alpha_{\ell+1}-\alpha_\ell)$,
--   $$\beta_\epsilon\big((\mu,1-\mu)^{\otimes n},(\lambda,1-\lambda)^{\otimes n}\big)=(1-\gamma)\beta_\ell+\gamma\beta_{\ell+1}\qquad(165).$$
--
--   Differences from the source:
--   - correction: γ = (α − α_ℓ(α))/(α_ℓ(α)+1 − α_ℓ(α)), "ℓ(ϵ) is the value of l satisfying α_ℓ ≤ ϵ ≤ α_ℓ+1" → γ = (ϵ − α_ℓ)/(α_{ℓ+1} − α_ℓ) for every ℓ with α_ℓ ≤ ϵ ≤ α_{ℓ+1} and α_ℓ < α_{ℓ+1}; reason: notation: the only free parameter is ϵ (the left side and ℓ(ϵ) are written in ϵ), and with this γ the randomised Neyman-Pearson test has type-I error exactly ϵ; ties: ℓ is not unique when α_ℓ = α_{ℓ+1} (0/0), and every admissible ℓ gives the same value; an admissible ℓ exists for every ϵ ∈ [0,1]; planning LP check (n ≤ 5, 300 random cases) agrees to 4e-8; no ϵ is excluded
--   - encoding: (µ, 1 − µ)^{⊗n}, j the number of outcomes of probability µ → bernProd n mu on Fin n → Fin 2, outcome 0 with probability mu; reason: j counts the zeros of the sample, as in (166)-(167)
--   - reading: "Let µ ≥ λ be two probabilities" → 0 ≤ lam ≤ mu ≤ 1; reason: literal
--   - encoding: ϵ ∈ [0,1] and ℓ ∈ {0, …, n} → no separate hypotheses; reason: α_ℓ ≥ 0 and α_{ℓ+1} ≤ 1 give ϵ ∈ [0,1], and α_ℓ < α_{ℓ+1} forces C(n, ℓ) ≠ 0, i.e. ℓ ≤ n; not repeated (trap 36); same instances
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Proposition 32, p. 12

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
import Definitions.hex_2e.hex_99.Def_FBConverseQC_Examples

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Proposition 32, p. 12, Eqs. (165)-(167) (corrected `γ`): for probabilities
`µ ≥ λ`, `β_ϵ((µ, 1 − µ)^{⊗n}, (λ, 1 − λ)^{⊗n}) = (1 − γ) β_ℓ + γ β_{ℓ+1}` for every `ℓ` with
`α_ℓ ≤ ϵ ≤ α_{ℓ+1}` and `α_ℓ < α_{ℓ+1}`, where `γ = (ϵ − α_ℓ)/(α_{ℓ+1} − α_ℓ)`. -/
theorem proposition_32 (n : ℕ) (mu lam : ℝ) (hlam0 : 0 ≤ lam) (hle : lam ≤ mu) (hmu1 : mu ≤ 1)
    (ϵ : ℝ) (ℓ : ℕ)
    (hα0 : alphaBin n mu ℓ ≤ ϵ) (hα1 : ϵ ≤ alphaBin n mu (ℓ + 1))
    (hlt : alphaBin n mu ℓ < alphaBin n mu (ℓ + 1)) :
    betaClassical ϵ (bernProd n mu) (bernProd n lam) =
      (1 - (ϵ - alphaBin n mu ℓ) / (alphaBin n mu (ℓ + 1) - alphaBin n mu ℓ)) * betaBin n lam ℓ +
        (ϵ - alphaBin n mu ℓ) / (alphaBin n mu (ℓ + 1) - alphaBin n mu ℓ) * betaBin n lam (ℓ + 1) := by sorry

end FBConverseQC
