-- Prove2me | Theorems.hex_c6.hex_ec.Thm_OnlineListLabeling_proposition4_intervalInverseMargin
-- name    : OnlineListLabeling.proposition4_intervalInverseMargin
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T19:35:16.001153+00:00
-- url     : https://prove2.me/theorems/c6ec5f1d-d801-55d7-8725-5c22340f4c65
-- title:
--   Proposition 4 — inverse margin on a general interval
-- statement:
--   A Zeno walk on $(\lambda-\varepsilon,\lambda+\varepsilon)$ starts at $\lambda$ and has step parameters bounded by $\delta\le 1/2$. For any fixed bound on $\ell\delta^2$, the expected reciprocal distance to the nearer endpoint after $\ell$ steps is $O(1/\varepsilon)$, uniformly in the center, positive radius, and adaptive step choices.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 8, Proposition 4. https://arxiv.org/pdf/2203.02763v3#page=9

import Definitions.hex_36.hex_d7.Def_OnlineListLabeling_ZenoWalk

namespace OnlineListLabeling

theorem proposition4_intervalInverseMargin :
    ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ (center radius δ : ℝ) (ℓ : ℕ), 0 < radius → 0 < δ → δ ≤ 1 / 2 →
        (ℓ : ℝ) * δ ^ 2 ≤ K → ∀ choose : Choices, BoundedChoices δ choose →
          inverseMarginMean center radius choose ℓ ≤ C / radius := by sorry

end OnlineListLabeling
