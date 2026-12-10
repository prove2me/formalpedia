-- Prove2me | Theorems.hex_61.hex_1b.Thm_RamanujanLostNotebook_PartI_corollary_13_2_1_location
-- name    : RamanujanLostNotebook.PartI.corollary_13_2_1_location
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:16.412547+00:00
-- url     : https://prove2.me/theorems/611b83ea-85f2-43b0-b510-02a9b07b6a46
-- title:
--   Unique zero in each corrected interval
-- statement:
--   For 0<q<1/4, each index 1≤i≤n determines exactly one real K_n zero in (-q^(-2i-1),-q^(1-2i)). Differs from the printed source: Corollary 13.2.1, p.288, prints the two interval endpoints in decreasing order. We reverse them, as already done in Section 13.3, p.289; this is our explicit correction of the interval notation. Independent pre-compile audit confirmation: at q=.2 the tested roots are -20.8565330651465 (n=3,i=1) and -607.750663953842 (n=4,i=2), with corrected interval margins 15.8565 and 482.751; the printed endpoint order gives negative margins. This supports the disclosed correction on p.288, not a proof of the universal zero claims.
--
--   **Discrepancy from the printed source.** Differs from the printed source: Corollary 13.2.1, p.288, prints the two interval endpoints in decreasing order. We reverse them, as already done in Section 13.3, p.289; this is our explicit correction of the interval notation. Independent pre-compile audit confirmation: at q=.2 the tested roots are -20.8565330651465 (n=3,i=1) and -607.750663953842 (n=4,i=2), with corrected interval margins 15.8565 and 482.751; the printed endpoint order gives negative margins. This supports the disclosed correction on p.288, not a proof of the universal zero claims.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Corollary 13.2.1, p. 288.

import Mathlib
import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_36.hex_ab.Def_RamanujanLostNotebook_PartI_ch13_ch13K

namespace RamanujanLostNotebook.PartI
theorem corollary_13_2_1_location (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n i : ℕ) (hi0 : 0 < i) (hin : i ≤ n) :
    ∃! x : ℝ, -(q ^ (2 * i + 1))⁻¹ < x ∧ x < -(q ^ (2 * i - 1))⁻¹ ∧
      ch13K (q : ℂ) n (x : ℂ) = 0 := by sorry
end RamanujanLostNotebook.PartI
