-- Prove2me | Theorems.hex_98.hex_36.Thm_RamanujanLostNotebook_PartI_entry_2_4_1
-- name    : RamanujanLostNotebook.PartI.entry_2_4_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:36:53.801988+00:00
-- url     : https://prove2.me/theorems/983613c8-c15a-4800-ba86-03d4ae8e19d2
-- title:
--   Fifth power at exp(-pi/sqrt(5))
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j; H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; S(q;r)=r*H(-q)/G(-q) for the same r; S(q)=S(q;q^(1/5)), with the positive real fifth root. All sums and products are on the indicated convergent domains. Fifth power at exp(-pi/sqrt(5)). Entry 2.4.1, printed p.72 / one-based PDF p.82.
--   Domain/quantifiers: a fixed-value identity, with no free parameters.
--   Assertion (with the definitions above): (Real.sqrt (5)) ≠ 0 ∧ (rrG (((-Real.exp (((-Real.pi) / Real.sqrt (5)))) : ℂ))) ≠ 0 ∧ 0 ≤ ((((((5 * Real.sqrt (5)) - 11) / 2) * (((5 * Real.sqrt (5)) - 11) / 2)) + 1)) ∧ (ch02SReal (Real.exp (((-Real.pi) / Real.sqrt (5)))) ^ 5) = (Real.sqrt ((((((5 * Real.sqrt (5)) - 11) / 2) * (((5 * Real.sqrt (5)) - 11) / 2)) + 1)) - (((5 * Real.sqrt (5)) - 11) / 2)) .
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.4.1, p. 72.

import Mathlib
import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem entry_2_4_1  :
    (Real.sqrt (5)) ≠ 0 ∧
    (rrG (((-Real.exp (((-Real.pi) / Real.sqrt (5)))) : ℂ))) ≠ 0 ∧
    0 ≤ ((((((5 * Real.sqrt (5)) - 11) / 2) * (((5 * Real.sqrt (5)) - 11) / 2)) + 1)) ∧
    (ch02SReal (Real.exp (((-Real.pi) / Real.sqrt (5)))) ^ 5) =
      (Real.sqrt ((((((5 * Real.sqrt (5)) - 11) / 2) * (((5 * Real.sqrt (5)) - 11) / 2)) + 1)) - (((5 * Real.sqrt (5)) - 11) / 2)) := by sorry
end RamanujanLostNotebook.PartI
