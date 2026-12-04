-- Prove2me | Theorems.hex_6c.hex_b9.Thm_OnlineListLabeling_lemma2_logSteps
-- name    : OnlineListLabeling.lemma2_logSteps
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T19:34:26.82022+00:00
-- url     : https://prove2.me/theorems/6cb9e686-96fb-5dd8-9ec2-dcd5ff2ffb27
-- title:
--   Lemma 2 — step size and conditional drift
-- statement:
--   In the unit-interval Zeno walk let $Y_i=\ln(1/(1-Z_i))$. For every past path and every legal choice of step parameter, the next update changes $Y_i$ by $O(\delta)$ in absolute value. The conditional mean increment, taken over the fresh fair sign, is $O(\delta^2)$.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 6, Lemma 2. https://arxiv.org/pdf/2203.02763v3#page=7

import Definitions.hex_36.hex_d7.Def_OnlineListLabeling_ZenoWalk

namespace OnlineListLabeling

theorem lemma2_logSteps :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
        ∀ (choose : Choices), BoundedChoices δ choose →
          ∀ (i : ℕ) (past : Fin i → Bool) (sign : Bool),
            let increment := fun b =>
              logDistance (zenoWalk 0 1 choose (i + 1) (extendPath past b)) -
                logDistance (zenoWalk 0 1 choose i past)
            |increment sign| ≤ C₁ * δ ∧ |mean increment| ≤ C₂ * δ ^ 2 := by sorry

end OnlineListLabeling
