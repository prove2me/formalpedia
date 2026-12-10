-- Prove2me | Theorems.hex_d8.hex_c1.Thm_RamanujanLostNotebook_PartI_proposition_2_3_1_b
-- name    : RamanujanLostNotebook.PartI.proposition_2_3_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:37:28.146669+00:00
-- url     : https://prove2.me/theorems/d8c19094-c697-47fe-82fd-f14d23880f2f
-- title:
--   Positive quadratic-root evaluation
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); (a;q)_infinity=prod_{k>=0}(1-a*q^k); F(q)=(q;q)_infinity, representing the book f(-q); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j; H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; S(q;r)=r*H(-q)/G(-q) for the same r; S(q)=S(q;q^(1/5)), with the positive real fifth root; FReal(q) is the real value of F(q); A1(n)=exp(pi*sqrt(n)/5)*FReal(-exp(-pi*sqrt(n)/5))/FReal(-exp(-5*pi*sqrt(n))). All sums and products are on the indicated convergent domains. Positive quadratic-root evaluation. Proposition 2.3.1, component b, printed p.69 / one-based PDF p.79.
--   Domain/quantifiers: (n : ℚ) (hn : 0 < n).
--   Assertion (with the definitions above): let A1 : ℝ := ch02A1 ((n : ℝ)); (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((n : ℝ))))) : ℂ))) ≠ 0 ∧ (ch02FReal ((-Real.exp ((-5 * (Real.sqrt ((n : ℝ)) * Real.pi)))))) ≠ 0 ∧ 0 ≤ ((n : ℝ)) ∧ 0 ≤ ((((((A1 ^ 1) - 1) / 2) * (((A1 ^ 1) - 1) / 2)) + 1)) ∧ (ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((n : ℝ))))) ^ 1) = (Real.sqrt ((((((A1 ^ 1) - 1) / 2) * (((A1 ^ 1) - 1) / 2)) + 1)) - (((A1 ^ 1) - 1) / 2)) . Differs from the printed source: the unstated n-domain is made explicit as a positive rational, following the class-invariant convention on p.66; n=0 has q=1 and is excluded. Differs from the printed source: c is substituted as the displayed affine expression rather than supplied by an equality premise.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unstated n-domain is made explicit as a positive rational, following the class-invariant convention on p.66; n=0 has q=1 and is excluded. Differs from the printed source: c is substituted as the displayed affine expression rather than supplied by an equality premise.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Proposition 2.3.1, p. 69.

import Mathlib
import Definitions.hex_07.hex_8e.Def_RamanujanLostNotebook_PartI_ch02_ch02A1
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
import Definitions.hex_23.hex_49.Def_RamanujanLostNotebook_PartI_ch02_ch02S
import Definitions.hex_8e.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02SReal
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem proposition_2_3_1_b (n : ℚ) (hn : 0 < n) :
    let A1 : ℝ := ch02A1 ((n : ℝ));
    (rrG (((-Real.exp (((-Real.pi) * Real.sqrt ((n : ℝ))))) : ℂ))) ≠ 0 ∧
    (ch02FReal ((-Real.exp ((-5 * (Real.sqrt ((n : ℝ)) * Real.pi)))))) ≠ 0 ∧
    0 ≤ ((n : ℝ)) ∧
    0 ≤ ((((((A1 ^ 1) - 1) / 2) * (((A1 ^ 1) - 1) / 2)) + 1)) ∧
    (ch02SReal (Real.exp (((-Real.pi) * Real.sqrt ((n : ℝ))))) ^ 1) =
      (Real.sqrt ((((((A1 ^ 1) - 1) / 2) * (((A1 ^ 1) - 1) / 2)) + 1)) - (((A1 ^ 1) - 1) / 2)) := by sorry
end RamanujanLostNotebook.PartI
