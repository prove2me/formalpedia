-- Prove2me | Theorems.hex_d4.hex_b5.Thm_RamanujanLostNotebook_PartI_entry_2_2_2
-- name    : RamanujanLostNotebook.PartI.entry_2_2_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:37:02.849435+00:00
-- url     : https://prove2.me/theorems/d4b5a692-0e19-4beb-a9d2-d5da24df2e64
-- title:
--   Explicit S evaluation
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j; H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; S(q;r)=r*H(-q)/G(-q) for the same r; S(q)=S(q;q^(1/5)), with the positive real fifth root. All sums and products are on the indicated convergent domains. Explicit S evaluation. Entry 2.2.2, printed p.62 / one-based PDF p.72.
--   Domain/quantifiers: a fixed-value identity, with no free parameters.
--   Assertion (with the definitions above): (Real.sqrt (35)) ≠ 0 ∧ (rrG (((-Real.exp (((-Real.pi) / Real.sqrt (35)))) : ℂ))) ≠ 0 ∧ 0 ≤ ((35 * (5 - (2 * Real.sqrt (5))))) ∧ 0 ≤ ((((5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 - (2 * Real.sqrt (5))))))) ∧ ch02SReal (Real.exp (((-Real.pi) / Real.sqrt (35)))) = Real.rpow ((((5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 - (2 * Real.sqrt (5))))))) ((1 / 5)) .
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.2.2, p. 62.

import Mathlib
import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem entry_2_2_2  :
    (Real.sqrt (35)) ≠ 0 ∧
    (rrG (((-Real.exp (((-Real.pi) / Real.sqrt (35)))) : ℂ))) ≠ 0 ∧
    0 ≤ ((35 * (5 - (2 * Real.sqrt (5))))) ∧
    0 ≤ ((((5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 - (2 * Real.sqrt (5))))))) ∧
    ch02SReal (Real.exp (((-Real.pi) / Real.sqrt (35)))) =
      Real.rpow ((((5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 - (2 * Real.sqrt (5))))))) ((1 / 5)) := by sorry
end RamanujanLostNotebook.PartI
