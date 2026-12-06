-- Prove2me | Theorems.hex_be.hex_48.Thm_RamanujanLostNotebook_PartI_entry_2_4_2
-- name    : RamanujanLostNotebook.PartI.entry_2_4_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:37:41.255345+00:00
-- url     : https://prove2.me/theorems/be48bb3f-ddd0-4abe-8492-ef44059ebade
-- title:
--   Fifth power at exp(-pi*sqrt(9/5))
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j; H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; S(q;r)=r*H(-q)/G(-q) for the same r; S(q)=S(q;q^(1/5)), with the positive real fifth root. All sums and products are on the indicated convergent domains. Fifth power at exp(-pi*sqrt(9/5)). Entry 2.4.2, printed p.73 / one-based PDF p.83.
--   Domain/quantifiers: a fixed-value identity, with no free parameters.
--   Assertion (with the definitions above): (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((9 / 5))))) : ℂ))) ≠ 0 ∧ (((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) ≠ 0 ∧ 0 ≤ (9 / 5 : ℝ) ∧ 0 ≤ ((((((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2) * (((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2)) + 1)) ∧ (ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((9 / 5))))) ^ 5) = (Real.sqrt ((((((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2) * (((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2)) + 1)) - (((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2)) . Differs from the printed source: the table value is an editorial completion (pp.57,71); a,b,c are substituted into the conclusion rather than assumed as a solution. The independent pre-compile audit confirms the substituted constant is equivalent to the printed formula, with scaled residual 8.02e-86 (85 agreeing digits) at its fixed input; this is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the table value is an editorial completion (pp.57,71); a,b,c are substituted into the conclusion rather than assumed as a solution. The independent pre-compile audit confirms the substituted constant is equivalent to the printed formula, with scaled residual 8.02e-86 (85 agreeing digits) at its fixed input; this is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.4.2, p. 73.

import Mathlib
import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem entry_2_4_2  :
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((9 / 5))))) : ℂ))) ≠ 0 ∧
    (((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) ≠ 0 ∧
    0 ≤ (9 / 5 : ℝ) ∧
    0 ≤ ((((((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2) * (((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2)) + 1)) ∧
    (ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((9 / 5))))) ^ 5) =
      (Real.sqrt ((((((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2) * (((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2)) + 1)) - (((((((2 * Real.sqrt (15)) + ((3 * Real.sqrt (5)) - 1)) / ((2 * Real.sqrt (15)) - ((3 * Real.sqrt (5)) - 1))) * 5) * Real.sqrt (5)) - 11) / 2)) := by sorry
end RamanujanLostNotebook.PartI
