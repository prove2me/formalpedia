-- Prove2me | Theorems.hex_c8.hex_ab.Thm_RamanujanLostNotebook_PartI_equation_10_2_6
-- name    : RamanujanLostNotebook.PartI.equation_10_2_6
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:39:21.276142+00:00
-- url     : https://prove2.me/theorems/c8abc075-be2f-4133-bea3-a7a1f7cb0878
-- title:
--   Corrected finite expansion for nu
-- statement:
--   For N≥0 and q^k≠1 for 1≤k≤2N, nu(N)=[W(0,N)+sum_(j=1)^N (-1)^j q^(j(5j-1)/2)(1+q^j)W(j,N)]/(q^(N+1);q)_N. Differs from the printed source: in (10.2.6), p.242, the isolated constant 1 is replaced by W(0,N), as required by (10.2.9) with alpha_0=1. At N=1,q=0.2 the printed right side is 0.9916666667 while nu(1)=1; the corrected expression gives 1. This is our correction derived algebraically from the book's finite Bailey theorem; the recorded numerical agreement is evidence, not a proof. Differs from the printed source: we make explicit the finite-denominator regularity left implicit in the display, excluding q^k=1 only for positive k up to the largest product index; q=0 is retained (our domain clarification). The independent pre-compile audit confirms the W(0,N) correction: at N=1 its printed-version relative residuals are 8.333333333e-3, 1.925915208e-1 and 2.012425032e-1 for q=0.2,-0.55,0.5+0.3i; its corrected residuals are 0 at the real points and 2.67e-82 at the complex point at 80-digit precision. Our separate 50-digit revision checks support at least 47 digits on the sampled regular points; numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: in (10.2.6), p.242, the isolated constant 1 is replaced by W(0,N), as required by (10.2.9) with alpha_0=1. At N=1,q=0.2 the printed right side is 0.9916666667 while nu(1)=1; the corrected expression gives 1. This is our correction derived algebraically from the book's finite Bailey theorem; the recorded numerical agreement is evidence, not a proof. Differs from the printed source: we make explicit the finite-denominator regularity left implicit in the display, excluding q^k=1 only for positive k up to the largest product index; q=0 is retained (our domain clarification). The independent pre-compile audit confirms the W(0,N) correction: at N=1 its printed-version relative residuals are 8.333333333e-3, 1.925915208e-1 and 2.012425032e-1 for q=0.2,-0.55,0.5+0.3i; its corrected residuals are 0 at the real points and 2.67e-82 at the complex point at 80-digit precision. Our separate 50-digit revision checks support at least 47 digits on the sampled regular points; numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.2, p. 242, eq. (10.2.6).

import Mathlib
import Definitions.hex_28.hex_66.Def_RamanujanLostNotebook_PartI_ch10_ch10Gaussian
import Definitions.hex_6d.hex_56.Def_RamanujanLostNotebook_PartI_ch10_ch10Nu
import Definitions.hex_b5.hex_85.Def_RamanujanLostNotebook_PartI_ch10_ch10W
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem equation_10_2_6 (q : ℂ) (N : ℕ)
    (hq : ∀ k : ℕ, 0 < k → k ≤ 2 * N → q ^ k ≠ 1) :
    ch10Nu q N =
      (ch10W q 0 N + ∑ j ∈ Finset.Icc 1 N,
        (-1 : ℂ) ^ j * q ^ (j * (5 * j - 1) / 2) *
          (1 + q ^ j) * ch10W q j N) / qPoch (q ^ (N + 1)) q N := by sorry
end RamanujanLostNotebook.PartI
