-- Prove2me | Theorems.hex_c1.hex_a9.Thm_RamanujanLostNotebook_PartI_entry_6_6_3_approximation
-- name    : RamanujanLostNotebook.PartI.entry_6_6_3_approximation
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:01:36.679978+00:00
-- url     : https://prove2.me/theorems/c1a9bcb8-34be-41cd-beed-98d1412792d9
-- title:
--   Algebraic approximation to q₀
-- statement:
--   With f(a)=2/(a−1+√((a+1)(a+5))) and g(a)=1/((a−1+√((a+1)(a+5)))/2+((a+3−√((a+1)(a+5)))/(a−1+√((a+1)(a+5))))³), q₀(a)=f(a)+O(a^(−8)) as a→+∞, and q₀ is an actual least positive regular zero for all sufficiently large a. Differs from the printed source: We give each displayed finite expansion an explicit eventual O bound, with a→+∞; unprinted ellipsis terms are not inferred. Independent pre-compile audit: The radical `f` and `O(a⁻⁸)` order agree; scaled residuals are bounded at all tested scales.
--
--   **Discrepancy from the printed source.** We give each displayed finite expansion an explicit eventual O bound, with a→+∞; unprinted ellipsis terms are not inferred. Independent pre-compile audit: The radical `f` and `O(a⁻⁸)` order agree; scaled residuals are bounded at all tested scales.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.3, p. 167, eq. (6.6.8).

import Mathlib
import Definitions.hex_05.hex_96.Def_RamanujanLostNotebook_PartI_ch06_ch6ApproxF
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_4d.hex_d9.Def_RamanujanLostNotebook_PartI_ch06_ch6LeastZero
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum
import Definitions.hex_0e.hex_6b.Def_RamanujanLostNotebook_PartI_ch06_ch6Zero
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_6_6_3_approximation  :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
      ch6LeastZero a (ch6Zero a) ∧ |ch6Zero a - ch6ApproxF a| ≤ C / a ^ 8 := by sorry
end RamanujanLostNotebook.PartI
