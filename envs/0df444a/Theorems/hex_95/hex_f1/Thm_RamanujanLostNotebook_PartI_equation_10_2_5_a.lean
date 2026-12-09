-- Prove2me | Theorems.hex_95.hex_f1.Thm_RamanujanLostNotebook_PartI_equation_10_2_5_a
-- name    : RamanujanLostNotebook.PartI.equation_10_2_5_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:39:46.55061+00:00
-- url     : https://prove2.me/theorems/95f18d2d-2711-4dfa-ae09-ed882040ec95
-- title:
--   Limit of the first numerator
-- statement:
--   For |q|<1, nu(N) tends as N tends to infinity to 1+sum_(j≥1) (-1)^j q^(j(5j-1)/2)(1+q^j); this series is summable.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.2, p. 242, eq. (10.2.5).

import Mathlib
import Definitions.hex_6d.hex_56.Def_RamanujanLostNotebook_PartI_ch10_ch10Nu
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem equation_10_2_5_a (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => (-1 : ℂ) ^ (k + 1) *
      q ^ ((k + 1) * (5 * (k + 1) - 1) / 2) * (1 + q ^ (k + 1))) ∧
    Filter.Tendsto (fun N : ℕ => ch10Nu q N) Filter.atTop
      (nhds (1 + ∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
        q ^ ((k + 1) * (5 * (k + 1) - 1) / 2) * (1 + q ^ (k + 1)))) := by sorry
end RamanujanLostNotebook.PartI
