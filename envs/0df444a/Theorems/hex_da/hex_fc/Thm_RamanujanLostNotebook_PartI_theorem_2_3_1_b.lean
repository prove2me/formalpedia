-- Prove2me | Theorems.hex_da.hex_fc.Thm_RamanujanLostNotebook_PartI_theorem_2_3_1_b
-- name    : RamanujanLostNotebook.PartI.theorem_2_3_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:40:02.062988+00:00
-- url     : https://prove2.me/theorems/dafcfa0d-0ea3-471d-a4e6-313bf384d755
-- title:
--   Class-invariant evaluation relation
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); (a;q)_infinity=prod_{k>=0}(1-a*q^k); F(q)=(q;q)_infinity, representing the book f(-q); chi(q)=(-q;q^2)_infinity; FReal(q) is the real value of F(q); Classg(n)=2^(-1/4)*exp(pi*sqrt(n)/24)*chi(-exp(-pi*sqrt(n))); A(n)=exp(2*pi*sqrt(n)/5)*FReal(exp(-2*pi*sqrt(n)/5))/FReal(exp(-10*pi*sqrt(n))). All sums and products are on the indicated convergent domains. Class-invariant evaluation relation. Theorem 2.3.1, component b, printed p.67 / one-based PDF p.77.
--   Domain/quantifiers: (n : ℚ) (hn : 0 < n).
--   Assertion (with the definitions above): let A : ℝ := ch02A ((n : ℝ)); let U : ℝ := Real.sqrt ((ch02Classg ((25 * (n : ℝ))) / ch02Classg (((n : ℝ) / 25)))); let H : ℝ := (U + (1 / U)); (ch02FReal (Real.exp ((-10 * (Real.sqrt ((n : ℝ)) * Real.pi))))) ≠ 0 ∧ (ch02Classg (((n : ℝ) / 25))) ≠ 0 ∧ ((Real.sqrt (5) * U)) ≠ 0 ∧ (A) ≠ 0 ∧ (U) ≠ 0 ∧ (Real.sqrt (5)) ≠ 0 ∧ (H) ≠ 0 ∧ 0 ≤ ((ch02Classg ((25 * (n : ℝ))) / ch02Classg (((n : ℝ) / 25)))) ∧ ((A / (Real.sqrt (5) * U)) + ((Real.sqrt (5) * U) / A)) = ((H ^ 2) * ((H / Real.sqrt (5)) - (Real.sqrt (5) / H))) . Differs from the printed source: the unstated n-domain is made explicit as a positive rational, following the class-invariant convention on p.66; n=0 has q=1 and is excluded.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unstated n-domain is made explicit as a positive rational, following the class-invariant convention on p.66; n=0 has q=1 and is excluded.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Theorem 2.3.1, p. 67, eq. (2.3.12).

import Mathlib
import Definitions.hex_15.hex_3d.Def_RamanujanLostNotebook_PartI_ch02_ch02A
import Definitions.hex_5f.hex_fe.Def_RamanujanLostNotebook_PartI_ch02_ch02Classg
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

namespace RamanujanLostNotebook.PartI
theorem theorem_2_3_1_b (n : ℚ) (hn : 0 < n) :
    let A : ℝ := ch02A ((n : ℝ));
    let U : ℝ := Real.sqrt ((ch02Classg ((25 * (n : ℝ))) / ch02Classg (((n : ℝ) / 25))));
    let H : ℝ := (U + (1 / U));
    (ch02FReal (Real.exp ((-10 * (Real.sqrt ((n : ℝ)) * Real.pi))))) ≠ 0 ∧
    (ch02Classg (((n : ℝ) / 25))) ≠ 0 ∧
    ((Real.sqrt (5) * U)) ≠ 0 ∧
    (A) ≠ 0 ∧
    (U) ≠ 0 ∧
    (Real.sqrt (5)) ≠ 0 ∧
    (H) ≠ 0 ∧
    0 ≤ ((ch02Classg ((25 * (n : ℝ))) / ch02Classg (((n : ℝ) / 25)))) ∧
    ((A / (Real.sqrt (5) * U)) + ((Real.sqrt (5) * U) / A)) =
      ((H ^ 2) * ((H / Real.sqrt (5)) - (Real.sqrt (5) / H))) := by sorry
end RamanujanLostNotebook.PartI
