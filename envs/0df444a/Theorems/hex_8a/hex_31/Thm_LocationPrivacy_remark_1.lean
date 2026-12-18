-- Prove2me | Theorems.hex_8a.hex_31.Thm_LocationPrivacy_remark_1
-- name    : LocationPrivacy.remark_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:54.417192+00:00
-- url     : https://prove2.me/theorems/8a31d5fc-0746-54fb-845d-408663570466
-- title:
--   Remark 1 — quasi-proportional allocation gives a participating ad positive propensity (corrected: requires $b_aq_a>0$)
-- statement:
--   Under the quasi-proportional rule $\pi^D(a\mid x_i)=b_aq_a/\sum_{j\in\mathcal A_i}b_jq_j$, if every eligible ad has $b_jq_j\ge0$, then an ad $a\in\mathcal A_i$ participating in the auction for impression $i$ with $b_aq_a>0$ has $\pi^D(a\mid x_i)>0$.
--
--   Differences from the source:
--   - correction: any ad participating in the auction ($\forall a\in\mathcal A_i$) has nonzero propensity → for $a\in\mathcal A_i$ with $b_aq_a>0$, assuming $b_jq_j\ge0$ for all $j\in\mathcal A_i$; reason: the page's own justification is "every ad with a positive $b_aq_a$"; excluded cases: $b_aq_a=0$ gives propensity $0$, and negative products can make the denominator nonpositive
-- source:
--   Mosaffa and Rafieian, The Privacy–Utility Trade-Off of Location Tracking in Ad Personalization, arXiv:2603.12374v1, Remark 1, p. 20 (PDF 20)

import Mathlib
import Definitions.hex_08.hex_79.Def_LocationPrivacy_QuasiProportional

namespace LocationPrivacy

/-- **Remark 1 (Overlap)** (Mosaffa and Rafieian, arXiv:2603.12374v1, Remark 1, p. 20, PDF 20), corrected: under
the quasi-proportional rule `π^D(a | x_i) = b_a q_a / ∑_{j ∈ A_i} b_j q_j`, an ad `a ∈ A_i`
participating in the auction for impression `i` with `b_a q_a > 0` has a strictly positive
propensity of being shown, provided every eligible ad has `b_j q_j ≥ 0`.

**Formalization Note.** The source says "any ad participating"; its justification on the same page
covers "every ad with a positive `b_a q_a`". The premises `b_a q_a > 0` and `b_j q_j ≥ 0` for
`j ∈ A_i` are the source-backed correction (with `b_a q_a = 0` the propensity is `0`). -/
theorem remark_1 {A : Type*} (E : Finset A) (b qs : A → ℝ) (a : A) (ha : a ∈ E)
    (hnonneg : ∀ j ∈ E, 0 ≤ b j * qs j) (hpos : 0 < b a * qs a) :
    0 < quasiPropensity E b qs a := by sorry

end LocationPrivacy
