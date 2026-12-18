-- Prove2me | Theorems.hex_4d.hex_64.Thm_EqualPay_lemma_4_4
-- name    : EqualPay.lemma_4_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:48.06563+00:00
-- url     : https://prove2.me/theorems/4d64b6c9-866e-516e-a7af-ccf5d00b518a
-- title:
--   Lemma 4.4 (Uninformative Queries Reveal No Information About G) — D_{f^(G)}(p) = D_{f'}(p)
-- statement:
--   For every integer $\ell\ge5$, every $G\subseteq A$ with $|G|=\ell^2$ and every price vector $p$ that is not informative with respect to $G$: the demand sets of $f^{(G)}$ and $f'$ at $p$ coincide (unscaled instances).
--
--   Differences from the source:
--   - encoding: the instances I^(G), I' scaled by 1/ℓ^7 so that f ∈ [0,1] (p. 17) → the unscaled instances (f up to ℓ^7, costs 1/(2ℓ^3)); reason: the lemma's quantities (demand sets at the given prices, equilibria, ratios, the bounds ℓ^4/2 and 2ℓ^3) are those the paper computes unscaled
--   - encoding: agents 1..ℓ^7, T_i = {(i−1)ℓ^3+1, …, iℓ^3} → 0-based: action j ∈ Fin ℓ^10 belongs to agent ⌊j/ℓ^3⌋ ∈ Fin ℓ^7; reason: relabelling
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma 4.4, p. 17 (proof pp. 17–18)

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_d9.hex_b6.Def_EqualPay_HardXOS

set_option autoImplicit false

namespace EqualPay

/-- **Lemma 4.4** (Uninformative Queries Reveal No Information About G; arXiv:2601.15478v2, p. 17). For any
`G ⊆ A` with `|G| = ℓ^2` and any price vector `p` uninformative with respect to `G`, `D_{f^(G)}(p) = D_{f'}(p)`.

**Formalization Note** On the unscaled instances of Section 4.1 (`ℓ ≥ 5`, `n = ℓ^7`, `ℓ^3` actions per agent);
`D_f(p)` is the set of all demand bundles. -/
theorem lemma_4_4 (ℓ : ℕ) (hℓ : 5 ≤ ℓ) (G : Finset (Fin (ℓ ^ 7))) (hG : G.card = ℓ ^ 2)
    (p : Fin (ℓ ^ 10) → ℝ) (hp : ¬ HardXOS.IsInformative ℓ p G) :
    (HardXOS.inst ℓ G).demandSet p = (HardXOS.instPrime ℓ).demandSet p := by sorry

end EqualPay
