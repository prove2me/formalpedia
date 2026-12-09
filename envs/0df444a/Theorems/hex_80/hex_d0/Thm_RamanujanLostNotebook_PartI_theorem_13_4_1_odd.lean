-- Prove2me | Theorems.hex_80.hex_d0.Thm_RamanujanLostNotebook_PartI_theorem_13_4_1_odd
-- name    : RamanujanLostNotebook.PartI.theorem_13_4_1_odd
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:35.984688+00:00
-- url     : https://prove2.me/theorems/80d0c104-d290-4918-a18b-851e2afb4656
-- title:
--   Analytic regularized odd theta
-- statement:
--   For every integer m and natural k, q^(m²+m) θ_(2m+1,k) extends analytically to the open complex unit disk, including q=0. Here θ_(r,k)=∑_(n∈Z)(-1)^n n(n-1)⋯(n-k+1)q^(n²+rn), and the extension combines the q-powers before summing. Differs from the printed source: q-powers are combined termwise before evaluation, giving the removable extension at q=0. This is our representation of the printed analytic object; multiplying totalized Laurent tsums separately would give the wrong q=0 value. Independent pre-compile audit confirmation: punctured theta comparisons at q=.3+.4i,-.6,.55i agree to at least 85 digits; ch13ThetaScaled 2 0 1 0=-1 whereas separately totalized multiplication gives 0. The p.291 extension convention is retained; numerical agreement does not prove analyticity.
--
--   **Discrepancy from the printed source.** Differs from the printed source: q-powers are combined termwise before evaluation, giving the removable extension at q=0. This is our representation of the printed analytic object; multiplying totalized Laurent tsums separately would give the wrong q=0 value. Independent pre-compile audit confirmation: punctured theta comparisons at q=.3+.4i,-.6,.55i agree to at least 85 digits; ch13ThetaScaled 2 0 1 0=-1 whereas separately totalized multiplication gives 0. The p.291 extension convention is retained; numerical agreement does not prove analyticity.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.4.1, p. 291.

import Mathlib
import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled

namespace RamanujanLostNotebook.PartI
theorem theorem_13_4_1_odd (m : ℤ) (k : ℕ) :
    AnalyticOnNhd ℂ (fun q : ℂ => ch13ThetaScaled (2 * m + 1) k (m * m + m).toNat q) (Metric.ball 0 1) := by sorry
end RamanujanLostNotebook.PartI
