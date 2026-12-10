-- Prove2me | Theorems.hex_53.hex_4f.Thm_RamanujanLostNotebook_PartI_lemma_14_2_5
-- name    : RamanujanLostNotebook.PartI.lemma_14_2_5
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:47:49.799841+00:00
-- url     : https://prove2.me/theorems/534f53eb-6359-44db-b386-756de78455ba
-- title:
--   Character Lambert expansion of the cubic eta quotient
-- statement:
--   For complex |q|<1, f(−q)⁹/f(−q³)³=1+9∑_{n≥1}((3n−1)²q^(3n−1)/(1−q^(3n−1))−(3n−2)²q^(3n−2)/(1−q^(3n−2))), with absolute convergence and nonzero denominator.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Lemma 14.2.5, p. 312, eq. (14.2.10).

import Mathlib
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem lemma_14_2_5 (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF (q ^ 3) ≠ 0 ∧
    HasSum (fun n : ℕ => ((3 * n + 2 : ℕ) : ℂ) ^ 2 * q ^ (3 * n + 2) / (1 - q ^ (3 * n + 2)) -
      ((3 * n + 1 : ℕ) : ℂ) ^ 2 * q ^ (3 * n + 1) / (1 - q ^ (3 * n + 1))) ((eulerF q ^ 9 / eulerF (q ^ 3) ^ 3 - 1) / 9) := by sorry
end RamanujanLostNotebook.PartI
