-- Prove2me | Theorems.hex_78.hex_1b.Thm_RamanujanLostNotebook_PartI_entry_2_2_4
-- name    : RamanujanLostNotebook.PartI.entry_2_2_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:36:53.019918+00:00
-- url     : https://prove2.me/theorems/781b29ad-659f-4473-af46-8a425e1869b0
-- title:
--   Explicit S evaluation
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j; H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; S(q;r)=r*H(-q)/G(-q) for the same r; S(q)=S(q;q^(1/5)), with the positive real fifth root. All sums and products are on the indicated convergent domains. Explicit S evaluation. Entry 2.2.4, printed p.64 / one-based PDF p.74.
--   Domain/quantifiers: a fixed-value identity, with no free parameters.
--   Assertion (with the definitions above): (Real.sqrt (15)) ≠ 0 ∧ (rrG (((-Real.exp (((-Real.pi) / Real.sqrt (15)))) : ℂ))) ≠ 0 ∧ 0 ≤ ((30 * (5 - Real.sqrt (5)))) ∧ 0 ≤ (((((5 * Real.sqrt (5)) - 3) + Real.sqrt ((30 * (5 - Real.sqrt (5))))) / 4)) ∧ ch02SReal (Real.exp (((-Real.pi) / Real.sqrt (15)))) = Real.rpow (((((5 * Real.sqrt (5)) - 3) + Real.sqrt ((30 * (5 - Real.sqrt (5))))) / 4)) ((1 / 5)) . Manuscript provenance: the editors supply the value omitted from Ramanujan's manuscript, as explained on printed p.65 / PDF p.75. The formula is literal in the printed book; this is not a mathematical discrepancy. The pre-compile audit confirms the printed formula at its fixed input (85 agreeing digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.2.4, p. 64, eq. (2.2.26).

import Mathlib
import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem entry_2_2_4  :
    (Real.sqrt (15)) ≠ 0 ∧
    (rrG (((-Real.exp (((-Real.pi) / Real.sqrt (15)))) : ℂ))) ≠ 0 ∧
    0 ≤ ((30 * (5 - Real.sqrt (5)))) ∧
    0 ≤ (((((5 * Real.sqrt (5)) - 3) + Real.sqrt ((30 * (5 - Real.sqrt (5))))) / 4)) ∧
    ch02SReal (Real.exp (((-Real.pi) / Real.sqrt (15)))) =
      Real.rpow (((((5 * Real.sqrt (5)) - 3) + Real.sqrt ((30 * (5 - Real.sqrt (5))))) / 4)) ((1 / 5)) := by sorry
end RamanujanLostNotebook.PartI
