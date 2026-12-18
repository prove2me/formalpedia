-- Prove2me | Theorems.hex_ad.hex_72.Thm_EqualPay_lemma_4_6
-- name    : EqualPay.lemma_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:09.181484+00:00
-- url     : https://prove2.me/theorems/ad721b6b-a21c-5485-aec7-655d6dcecfb1
-- title:
--   Lemma 4.6 (Lower Bound for Optimum) — α^eq(1/(2ℓ²), G) induces T|G with profit ≥ ℓ⁴/2
-- statement:
--   For every integer $\ell\ge5$ and $G$ with $|G|=\ell^2$, on the unscaled $I^{(G)}$: $T|_G\in NE(\alpha^{eq}(1/(2\ell^2),G))$ and $(1-\sum_i\alpha_i)f(T|_G)\ge\ell^4/2$.
--
--   Differences from the source:
--   - encoding: the instances I^(G), I' scaled by 1/ℓ^7 so that f ∈ [0,1] (p. 17) → the unscaled instances (f up to ℓ^7, costs 1/(2ℓ^3)); reason: the lemma's quantities (demand sets at the given prices, equilibria, ratios, the bounds ℓ^4/2 and 2ℓ^3) are those the paper computes unscaled
--   - encoding: agents 1..ℓ^7, T_i = {(i−1)ℓ^3+1, …, iℓ^3} → 0-based: action j ∈ Fin ℓ^10 belongs to agent ⌊j/ℓ^3⌋ ∈ Fin ℓ^7; reason: relabelling
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma 4.6, p. 18 (proof pp. 18–19)

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_d9.hex_b6.Def_EqualPay_HardXOS

set_option autoImplicit false

namespace EqualPay

/-- **Lemma 4.6** (Lower Bound for Optimum; arXiv:2601.15478v2, p. 18). For any `G ⊆ A` with `|G| = ℓ^2`, the
equal-pay contract `α = α^eq(1/(2ℓ^2), G)` induces the equilibrium `T|_G` and
`(1 − Σ_i α_i) f(T|_G) ≥ (1/2) ℓ^4`.

**Formalization Note** On the unscaled instance `I^(G)` (`ℓ ≥ 5`). -/
theorem lemma_4_6 (ℓ : ℕ) (hℓ : 5 ≤ ℓ) (G : Finset (Fin (ℓ ^ 7))) (hG : G.card = ℓ ^ 2) :
    (HardXOS.inst ℓ G).IsNE (alphaEq (1 / (2 * (ℓ : ℝ) ^ 2)) G) ((HardXOS.inst ℓ G).fullProfile G) ∧
    (ℓ : ℝ) ^ 4 / 2 ≤
      (HardXOS.inst ℓ G).principalUtil (alphaEq (1 / (2 * (ℓ : ℝ) ^ 2)) G) ((HardXOS.inst ℓ G).fullProfile G) := by sorry

end EqualPay
