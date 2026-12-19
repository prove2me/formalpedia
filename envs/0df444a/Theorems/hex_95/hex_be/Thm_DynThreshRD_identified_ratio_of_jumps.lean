-- Prove2me | Theorems.hex_95.hex_be.Thm_DynThreshRD_identified_ratio_of_jumps
-- name    : DynThreshRD.identified_ratio_of_jumps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:19:44.220131+00:00
-- url     : https://prove2.me/theorems/95be4ff2-3ebe-5c42-9304-8fda1a31e2e4
-- title:
--   The identified ratio and its positive first stage
-- statement:
--   Let $G_R$ denote the discounted density-weighted sum of the action jumps for response $R$, and let $\Delta\mu_R(c)$ denote the difference of the pooled one-sided response means at the cutoff. Under Assumptions 3–5 and the discount convention,
--   $$\Delta\mu_A(c)>0,\qquad \frac{G_Y}{G_A}=\frac{\Delta\mu_Y(c)}{\Delta\mu_A(c)}.$$
--   This identifies the centering and the denominator used when applying the ratio delta method in Theorem 5.
-- source:
--   Ghosh and Wager, https://arxiv.org/pdf/2512.15244v2, Appendix B.5, p. 33, immediately following (B.14), using (9) and (12).

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions
open DynThreshRD

theorem DynThreshRD.identified_ratio_of_jumps (M : Model) (T : ℕ∞) (γ c : ℝ) (f : (t : ℕ) → PHist t → ℝ → ℝ)
    (K : ℝ → ℝ) (hd : DiscountOK T γ) (h3 : Assumption3 M T γ c f)
    (h4 : Assumption4 M T γ c f) (h5 : Assumption5 M T γ c f K) :
    0 < tauR M T γ c f .A ∧ ratio9 M T γ c f = tauR M T γ c f .Y / tauR M T γ c f .A := by sorry
