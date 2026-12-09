-- Prove2me | Theorems.hex_d9.hex_92.Thm_RamanujanLostNotebook_PartI_equation_10_2_5_b
-- name    : RamanujanLostNotebook.PartI.equation_10_2_5_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:39:09.443526+00:00
-- url     : https://prove2.me/theorems/d99252f9-0a70-47eb-ace1-559761358be9
-- title:
--   Signed numerator series as a bilateral theta series
-- statement:
--   For |q|<1, 1+sum_(j≥1) (-1)^j q^(j(5j-1)/2)(1+q^j)=f(-q²,-q³); the unilateral series is summable.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.2, p. 242, eq. (10.2.5).

import Mathlib
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem equation_10_2_5_b (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => (-1 : ℂ) ^ (k + 1) *
      q ^ ((k + 1) * (5 * (k + 1) - 1) / 2) * (1 + q ^ (k + 1))) ∧
    1 + (∑' k : ℕ, (-1 : ℂ) ^ (k + 1) *
      q ^ ((k + 1) * (5 * (k + 1) - 1) / 2) * (1 + q ^ (k + 1))) =
      ramanujanTheta (-(q ^ 2)) (-(q ^ 3)) := by sorry
end RamanujanLostNotebook.PartI
