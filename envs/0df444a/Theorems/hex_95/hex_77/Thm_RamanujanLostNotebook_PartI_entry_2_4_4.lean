-- Prove2me | Theorems.hex_95.hex_77.Thm_RamanujanLostNotebook_PartI_entry_2_4_4
-- name    : RamanujanLostNotebook.PartI.entry_2_4_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:38:48.393063+00:00
-- url     : https://prove2.me/theorems/9577b841-957f-4465-8f43-0b888bd13392
-- title:
--   Fifth power at exp(-pi*sqrt(13/5))
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j; H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; S(q;r)=r*H(-q)/G(-q) for the same r; S(q)=S(q;q^(1/5)), with the positive real fifth root. All sums and products are on the indicated convergent domains. Fifth power at exp(-pi*sqrt(13/5)). Entry 2.4.4, printed p.74 / one-based PDF p.84.
--   Domain/quantifiers: a fixed-value identity, with no free parameters.
--   Assertion (with the definitions above): (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((13 / 5))))) : ℂ))) ≠ 0 ∧ ((Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) ≠ 0 ∧ 0 ≤ (13 / 5 : ℝ) ∧ 0 ≤ ((Real.sqrt (65) + 7)) ∧ 0 ≤ ((Real.sqrt (65) - 1)) ∧ 0 ≤ ((Real.sqrt (65) + 9)) ∧ 0 ≤ ((((((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2) * (((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2)) + 1)) ∧ (ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((13 / 5))))) ^ 5) = (Real.sqrt ((((((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2) * (((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2)) + 1)) - (((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2)) . Differs from the printed source: this is an editorial table completion (pp.57,71); the positive printed A1prime squared value is cubed and substituted for c. The independent pre-compile audit confirms the substituted constant is equivalent to the printed formula, with scaled residual 1.60e-85 (84 agreeing digits) at its fixed input; this is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: this is an editorial table completion (pp.57,71); the positive printed A1prime squared value is cubed and substituted for c. The independent pre-compile audit confirms the substituted constant is equivalent to the printed formula, with scaled residual 1.60e-85 (84 agreeing digits) at its fixed input; this is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.4.4, p. 74.

import Mathlib
import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem entry_2_4_4  :
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((13 / 5))))) : ℂ))) ≠ 0 ∧
    ((Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) ≠ 0 ∧
    0 ≤ (13 / 5 : ℝ) ∧
    0 ≤ ((Real.sqrt (65) + 7)) ∧
    0 ≤ ((Real.sqrt (65) - 1)) ∧
    0 ≤ ((Real.sqrt (65) + 9)) ∧
    0 ≤ ((((((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2) * (((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2)) + 1)) ∧
    (ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((13 / 5))))) ^ 5) =
      (Real.sqrt ((((((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2) * (((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2)) + 1)) - (((((((Real.sqrt ((Real.sqrt (65) + 7)) - Real.sqrt ((Real.sqrt (65) - 1))) / (Real.sqrt ((Real.sqrt (65) + 9)) - Real.sqrt ((Real.sqrt (65) + 7)))) * Real.sqrt (5)) / 2) ^ 3) - 11) / 2)) := by sorry
end RamanujanLostNotebook.PartI
