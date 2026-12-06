-- Prove2me | Theorems.hex_bc.hex_c4.Thm_RamanujanLostNotebook_PartI_entry_2_2_3
-- name    : RamanujanLostNotebook.PartI.entry_2_2_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:38:39.005918+00:00
-- url     : https://prove2.me/theorems/bcc4eb78-6d0e-4c38-b946-e9388d009f22
-- title:
--   Explicit S evaluation
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j; H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; S(q;r)=r*H(-q)/G(-q) for the same r; S(q)=S(q;q^(1/5)), with the positive real fifth root. All sums and products are on the indicated convergent domains. Explicit S evaluation. Entry 2.2.3, printed p.63 / one-based PDF p.73.
--   Domain/quantifiers: a fixed-value identity, with no free parameters.
--   Assertion (with the definitions above): (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((7 / 5))))) : ℂ))) ≠ 0 ∧ 0 ≤ (7 / 5 : ℝ) ∧ 0 ≤ ((35 * (5 + (2 * Real.sqrt (5))))) ∧ 0 ≤ ((((-5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 + (2 * Real.sqrt (5))))))) ∧ ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((7 / 5))))) = Real.rpow ((((-5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 + (2 * Real.sqrt (5))))))) ((1 / 5)) .
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.2.3, p. 63, eq. (2.2.25).

import Mathlib
import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem entry_2_2_3  :
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((7 / 5))))) : ℂ))) ≠ 0 ∧
    0 ≤ (7 / 5 : ℝ) ∧
    0 ≤ ((35 * (5 + (2 * Real.sqrt (5))))) ∧
    0 ≤ ((((-5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 + (2 * Real.sqrt (5))))))) ∧
    ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((7 / 5))))) =
      Real.rpow ((((-5 * Real.sqrt (5)) - 7) + Real.sqrt ((35 * (5 + (2 * Real.sqrt (5))))))) ((1 / 5)) := by sorry
end RamanujanLostNotebook.PartI
