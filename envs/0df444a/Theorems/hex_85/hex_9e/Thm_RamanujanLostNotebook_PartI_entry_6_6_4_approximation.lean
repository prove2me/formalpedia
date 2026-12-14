-- Prove2me | Theorems.hex_85.hex_9e.Thm_RamanujanLostNotebook_PartI_entry_6_6_4_approximation
-- name    : RamanujanLostNotebook.PartI.entry_6_6_4_approximation
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:02:17.563099+00:00
-- url     : https://prove2.me/theorems/859e86bd-9157-4147-8753-7539648f2fd4
-- title:
--   Algebraic approximation to q₀
-- statement:
--   With f(a)=2/(a−1+√((a+1)(a+5))) and g(a)=1/((a−1+√((a+1)(a+5)))/2+((a+3−√((a+1)(a+5)))/(a−1+√((a+1)(a+5))))³), q₀(a)=g(a)+O(a^(−11)) as a→+∞, and q₀ is an actual least positive regular zero for all sufficiently large a. Differs from the printed source: We give each displayed finite expansion an explicit eventual O bound, with a→+∞; unprinted ellipsis terms are not inferred. The book authors replace the manuscript’s exact q₀=g(a) by q₀=g(a)+O(a^(−11)), and supply the eleventh comparison term. Independent pre-compile audit: The authors' correction from exact equality to `O(a⁻¹¹)` is represented correctly.
--
--   **Discrepancy from the printed source.** We give each displayed finite expansion an explicit eventual O bound, with a→+∞; unprinted ellipsis terms are not inferred. The book authors replace the manuscript’s exact q₀=g(a) by q₀=g(a)+O(a^(−11)), and supply the eleventh comparison term. Independent pre-compile audit: The authors' correction from exact equality to `O(a⁻¹¹)` is represented correctly.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.4, p. 168, eq. (6.6.11).

import Mathlib
import Definitions.hex_b9.hex_be.Def_RamanujanLostNotebook_PartI_ch06_ch6ApproxG
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_4d.hex_d9.Def_RamanujanLostNotebook_PartI_ch06_ch6LeastZero
import Definitions.hex_34.hex_a8.Def_RamanujanLostNotebook_PartI_ch06_ch6RRDen
import Definitions.hex_90.hex_32.Def_RamanujanLostNotebook_PartI_ch06_ch6RRNum
import Definitions.hex_0e.hex_6b.Def_RamanujanLostNotebook_PartI_ch06_ch6Zero
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch

namespace RamanujanLostNotebook.PartI
theorem entry_6_6_4_approximation  :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
      ch6LeastZero a (ch6Zero a) ∧ |ch6Zero a - ch6ApproxG a| ≤ C / a ^ 11 := by sorry
end RamanujanLostNotebook.PartI
