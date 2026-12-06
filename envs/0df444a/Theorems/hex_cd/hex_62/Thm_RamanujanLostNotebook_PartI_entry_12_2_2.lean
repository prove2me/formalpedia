-- Prove2me | Theorems.hex_cd.hex_62.Thm_RamanujanLostNotebook_PartI_entry_12_2_2
-- name    : RamanujanLostNotebook.PartI.entry_12_2_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T04:32:28.140291+00:00
-- url     : https://prove2.me/theorems/cd6240b8-90d1-4b49-b172-9101ae52adca
-- title:
--   Reciprocal theta partial fraction expansion
-- statement:
--   Let q be complex with 0<|q|<1, and let a be a nonzero complex number. Conventions: qPochInf(x,b)=∏_{k≥0}(1−x b^k). Assume ∀ n : ℤ, (1 - (a * (q ^ n))) ≠ 0; ((qPochInf (a) (q)) * (qPochInf ((q / a)) (q))) ≠ 0. Put s0(n)=((((-1) ^ n) * (q ^ ((n * (n + 1)) / 2))) / (1 - (a * (q ^ n)))) (n∈ℤ). Then every listed series is absolutely convergent and, writing Sj=∑s_j(n) over its stated index set, S0 = (((qPochInf (q) (q)) ^ 2) / ((qPochInf (a) (q)) * (qPochInf ((q / a)) (q)))). Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. We use 0<|q|<1 because integer powers in bilateral denominators require q≠0; the possible removable q=0 limit is not asserted.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we make the implicit open-disk domain and all denominator nonvanishing conditions explicit, and assert convergence in the conclusion rather than assume it. We use 0<|q|<1 because integer powers in bilateral denominators require q≠0; the possible removable q=0 limit is not asserted.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 12, Entry 12.2.2, p. 264, eq. (12.2.9).

import Mathlib
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem entry_12_2_2 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (a : ℂ) (ha : a ≠ 0)
    (hd0 : ∀ n : ℤ, (1 - (a * (q ^ n))) ≠ 0)
    (hd1 : ((qPochInf (a) (q)) * (qPochInf ((q / a)) (q))) ≠ 0) :
    let s0 : ℤ → ℂ := fun n => ((((-1 : ℂ) ^ n) * (q ^ ((n * (n + 1)) / 2))) / (1 - (a * (q ^ n))))
    Summable s0 ∧
      (∑' n : ℤ, s0 n) = (((qPochInf (q) (q)) ^ 2) / ((qPochInf (a) (q)) * (qPochInf ((q / a)) (q)))) := by sorry
end RamanujanLostNotebook.PartI
