-- Prove2me | Theorems.hex_d1.hex_01.Thm_DiffusionBanner_myerson_price_truthful
-- name    : DiffusionBanner.myerson_price_truthful
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:32:22.594219+00:00
-- url     : https://prove2.me/theorems/d101ec45-3621-5b91-8f23-e0319f688dad
-- title:
--   Price rule (7) of the expected alignment is truthful for any monotone randomized allocation rule
-- statement:
--   Let $\mu$ be a randomized allocation rule (bid profile $b\mapsto$ law $\mu(b)$ of the output image) and $\alpha_i=\alpha(\cdot,c_i)$ measurable alignments with values in $[0,1]$, and let $x_i(b)=\int\alpha_i\,d\mu(b)$ be the expected alignment. Then
--
--   1. **(expected value)** for every bidder $i$, type $m$ and bid profile $b$, the expected value of bidder $i$ is $\int m\,\alpha_i\,d\mu(b) = m\,x_i(b)$;
--   2. **(truthfulness)** for every bidder $i$ and others' bids $b_{-i}$ such that $z\mapsto x_i(z,b_{-i})$ is monotone non-decreasing on $[0,\infty)$, the price rule (7), $p_i(b) = b_i\,x_i(b) - \int_0^{b_i}x_i(z,b_{-i})\,dz$, makes truthful bidding dominant in expected utility: for every type $m\ge0$ and bid $b'\ge0$,
--   $$\int m\,\alpha_i\,d\mu(m,b_{-i}) - p_i(m,b_{-i}) \;\ge\; \int m\,\alpha_i\,d\mu(b',b_{-i}) - p_i(b',b_{-i}).$$
--
--   Differences from the source:
--   - generalization: the paper's allocation rule (k composite-score reverse-diffusion samples, output the bid-welfare maximizer) → every randomized allocation rule μ, a map from bid profiles to probability laws of images; reason: the argument uses only the output law; the paper's rule is one such map
--   - generalization: "if our allocation rule was indeed monotone non-decreasing" (every bidder, every b_{-i}) → monotonicity assumed, and truthfulness concluded, for one bidder i and one profile b_{-i}; reason: quantifying over i and b_{-i} gives the mechanism-wide statement
--   - generalization: types m ≥ 0 and bids in ℝ≥0 → part (a) for every real m and real bid profile, part (b) for arbitrary real others' bids (own type and bid still ≥ 0); reason: neither step uses these signs; the paper's domain is a special case
--   - encoding: alignment α(·, c_i) with values in [0, 1] → measurable with values in [0, 1]; reason: the paper takes expectations of α(I, c_i), which presumes measurability; only cases where that expectation is undefined are excluded
-- source:
--   Sun, Huang, Zhu, Daras and Daskalakis, Diffusion Based Auctions for Multi-Winner Banner Ads, arXiv:2610.14473v1, Section 3.5.1, p. 11 (also Section 1, p. 5, and Figure 2)

import Mathlib
import Definitions.hex_ef.hex_b2.Def_DiffusionBanner_Mechanism
import Definitions.hex_59.hex_5d.Def_DiffusionBanner_Setting

namespace DiffusionBanner

open MeasureTheory Function

/-- **Truthfulness of price rule (7) for the expected-alignment allocation** (Sun, Huang, Zhu,
Daras and Daskalakis, *Diffusion Based Auctions for Multi-Winner Banner Ads*,
arXiv:2610.14473v1, Section 3.5.1, truthfulness of price rule (7) for the expected-alignment
allocation, p. 11).

Let `μ` be a randomized allocation rule (bid profile ↦ law of the output image) and `α` the
bidders' alignments (measurable, values in `[0, 1]`), and let `x_i(b) = E[α(I, c_i)]` be the
expected alignment. Then
(a) the expected value `E[m · α(I, c_i)]` of a bidder `i` of type `m` at the bid profile `b`
equals `m · x_i(b)`; and
(b) for every bidder `i` and others' bids `b_{-i}` such that `z ↦ x_i(z, b_{-i})` is monotone
non-decreasing on `[0, ∞)`, truthful bidding is dominant under the price rule (7): for every type
`m ≥ 0` and bid `b' ≥ 0`,
`E[m·α(I, c_i) | (m, b_{-i})] − p_i(m, b_{-i}) ≥ E[m·α(I, c_i) | (b', b_{-i})] − p_i(b', b_{-i})`.

**Formalization Note.**
* The allocation rule is any map from bid profiles to probability laws of images; the paper's
  rule (k reverse-diffusion samples, output the bid-welfare maximizer) is one such map, so the
  statement covers it without formalizing diffusion or CLIP.
* The expected value is the integral of the value `m · α_i`, not `m · x_i` by definition, so (a)
  has content. Part (a) holds for every real `m` and every real bid profile.
* Part (b) is per slice `(i, b_{-i})`: the monotonicity hypothesis is needed only for the bidder
  and the others' bids considered ("if our allocation rule was indeed monotone non-decreasing").
  The others' bids are arbitrary reals (the paper's `ℝ≥0` is a special case).
* Measurability of `α_i` is part of `IsAlignment`; it makes the expectation meaningful. -/
theorem myerson_price_truthful {Img : Type*} [MeasurableSpace Img] {n : ℕ}
    (μ : RandomizedAllocation Img n) (α : Fin n → Img → ℝ) (hα : IsAlignment α) :
    (∀ (i : Fin n) (m : ℝ) (b : Fin n → ℝ),
        expectedValue μ α i m b = m * expectedAlignment μ α b i) ∧
      ∀ (i : Fin n) (b : Fin n → ℝ),
        MonotoneOn (fun z => expectedAlignment μ α (update b i z) i) (Set.Ici 0) →
        ∀ m : ℝ, 0 ≤ m → ∀ b' : ℝ, 0 ≤ b' →
          expectedUtility μ α i m (update b i b') ≤ expectedUtility μ α i m (update b i m) := by sorry

end DiffusionBanner
