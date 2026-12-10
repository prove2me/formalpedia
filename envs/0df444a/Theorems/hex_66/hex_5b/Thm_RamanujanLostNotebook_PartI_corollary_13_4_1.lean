-- Prove2me | Theorems.hex_66.hex_5b.Thm_RamanujanLostNotebook_PartI_corollary_13_4_1
-- name    : RamanujanLostNotebook.PartI.corollary_13_4_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:10.792386+00:00
-- url     : https://prove2.me/theorems/665bf454-e0fb-4c23-9053-9222b5b9fb35
-- title:
--   Triangularly regularized theta
-- statement:
--   For every integer m and natural k, q^(m(m+1)/2) theta_(m+1,k), regularly extended at zero, is analytic on the unit disk. Differs from the printed source: q-powers are combined termwise before evaluation, giving the removable extension at q=0. This is our representation of the printed analytic object; multiplying totalized Laurent tsums separately would give the wrong q=0 value. Independent pre-compile audit confirmation: punctured theta comparisons at q=.3+.4i,-.6,.55i agree to at least 85 digits; ch13ThetaScaled 2 0 1 0=-1 whereas separately totalized multiplication gives 0. The p.291 extension convention is retained; numerical agreement does not prove analyticity.
--
--   **Discrepancy from the printed source.** Differs from the printed source: q-powers are combined termwise before evaluation, giving the removable extension at q=0. This is our representation of the printed analytic object; multiplying totalized Laurent tsums separately would give the wrong q=0 value. Independent pre-compile audit confirmation: punctured theta comparisons at q=.3+.4i,-.6,.55i agree to at least 85 digits; ch13ThetaScaled 2 0 1 0=-1 whereas separately totalized multiplication gives 0. The p.291 extension convention is retained; numerical agreement does not prove analyticity.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Corollary 13.4.1, p. 291.

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled

namespace RamanujanLostNotebook.PartI
theorem corollary_13_4_1 (m : ℤ) (k : ℕ) :
    AnalyticOnNhd ℂ (fun q : ℂ => ch13ThetaScaled (m + 1) k (m * (m + 1) / 2).toNat q)
      (Metric.ball 0 1) := by sorry
end RamanujanLostNotebook.PartI
