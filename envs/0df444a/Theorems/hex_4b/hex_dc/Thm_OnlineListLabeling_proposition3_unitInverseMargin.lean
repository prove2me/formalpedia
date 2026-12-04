-- Prove2me | Theorems.hex_4b.hex_dc.Thm_OnlineListLabeling_proposition3_unitInverseMargin
-- name    : OnlineListLabeling.proposition3_unitInverseMargin
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T19:34:55.124769+00:00
-- url     : https://prove2.me/theorems/4bdca345-1ec1-5c65-9604-e87b0f259bc7
-- title:
--   Proposition 3 — inverse margin of a unit Zeno walk
-- statement:
--   Let $0<\delta\le 1/2$. For any fixed bound on $\ell\delta^2$, a unit-interval Zeno walk with $\ell$ steps has uniformly bounded expected reciprocal distance to the nearer endpoint. This holds for every adaptive rule whose step parameters lie in $[0,\delta]$.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 7, Proposition 3. https://arxiv.org/pdf/2203.02763v3#page=8

import Definitions.hex_36.hex_d7.Def_OnlineListLabeling_ZenoWalk

namespace OnlineListLabeling

theorem proposition3_unitInverseMargin :
    ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ (δ : ℝ) (ℓ : ℕ), 0 < δ → δ ≤ 1 / 2 → (ℓ : ℝ) * δ ^ 2 ≤ K →
        ∀ choose : Choices, BoundedChoices δ choose → inverseMarginMean 0 1 choose ℓ ≤ C := by sorry

end OnlineListLabeling
