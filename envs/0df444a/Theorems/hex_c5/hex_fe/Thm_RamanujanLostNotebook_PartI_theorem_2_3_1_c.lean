-- Prove2me | Theorems.hex_c5.hex_fe.Thm_RamanujanLostNotebook_PartI_theorem_2_3_1_c
-- name    : RamanujanLostNotebook.PartI.theorem_2_3_1_c
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:38:17.509021+00:00
-- url     : https://prove2.me/theorems/c5feed51-ed3a-44df-b154-61b10d261812
-- title:
--   Class-invariant evaluation relation
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); (a;q)_infinity=prod_{k>=0}(1-a*q^k); F(q)=(q;q)_infinity, representing the book f(-q); chi(q)=(-q;q^2)_infinity; FReal(q) is the real value of F(q); ClassG(n)=2^(-1/4)*exp(pi*sqrt(n)/24)*chi(exp(-pi*sqrt(n))); A1(n)=exp(pi*sqrt(n)/5)*FReal(-exp(-pi*sqrt(n)/5))/FReal(-exp(-5*pi*sqrt(n))). All sums and products are on the indicated convergent domains. Class-invariant evaluation relation. Theorem 2.3.1, component c, printed p.67 / one-based PDF p.77.
--   Domain/quantifiers: (n : ℚ) (hn : 0 < n).
--   Assertion (with the definitions above): let A1 : ℝ := ch02A1 ((n : ℝ)); let V : ℝ := Real.sqrt ((ch02ClassG ((25 * (n : ℝ))) / ch02ClassG (((n : ℝ) / 25)))); let D : ℝ := (V - (1 / V)); (ch02FReal ((-Real.exp ((-5 * (Real.sqrt ((n : ℝ)) * Real.pi)))))) ≠ 0 ∧ (ch02ClassG (((n : ℝ) / 25))) ≠ 0 ∧ (Real.sqrt (5)) ≠ 0 ∧ ((A1 * V)) ≠ 0 ∧ (V) ≠ 0 ∧ 0 ≤ ((ch02ClassG ((25 * (n : ℝ))) / ch02ClassG (((n : ℝ) / 25)))) ∧ (((A1 * V) / Real.sqrt (5)) - (Real.sqrt (5) / (A1 * V))) = (((D ^ 3) / Real.sqrt (5)) + (Real.sqrt (5) * D)) . Differs from the printed source: the unstated n-domain is made explicit as a positive rational, following the class-invariant convention on p.66; n=0 has q=1 and is excluded. Differs from the printed source: D^2*(D/sqrt(5)+sqrt(5)/D) is written as D^3/sqrt(5)+sqrt(5)*D, D=V-1/V, extending the removable case n=1 where V=1. This cancellation is ours and follows algebraically on D!=0; the extension at n=1 separately requires proof. The independent pre-compile audit confirms V(1/25)=0.212332300525998864378853919896 and V(1)=1 to its reported precision. Our fresh 50-digit checks at n=1/25 and n=1 support the unchanged equalities with scaled residuals at most 3.88e-50; numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the unstated n-domain is made explicit as a positive rational, following the class-invariant convention on p.66; n=0 has q=1 and is excluded. Differs from the printed source: D^2*(D/sqrt(5)+sqrt(5)/D) is written as D^3/sqrt(5)+sqrt(5)*D, D=V-1/V, extending the removable case n=1 where V=1. This cancellation is ours and follows algebraically on D!=0; the extension at n=1 separately requires proof. The independent pre-compile audit confirms V(1/25)=0.212332300525998864378853919896 and V(1)=1 to its reported precision. Our fresh 50-digit checks at n=1/25 and n=1 support the unchanged equalities with scaled residuals at most 3.88e-50; numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Theorem 2.3.1, p. 67, eq. (2.3.13).

import Mathlib
import Definitions.hex_07.hex_8e.Def_RamanujanLostNotebook_PartI_ch02_ch02A1
import Definitions.hex_3b.hex_33.Def_RamanujanLostNotebook_PartI_ch02_ch02ClassG__3b3349
import Definitions.hex_ed.hex_97.Def_RamanujanLostNotebook_PartI_ch02_ch02FReal
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

namespace RamanujanLostNotebook.PartI
theorem theorem_2_3_1_c (n : ℚ) (hn : 0 < n) :
    let A1 : ℝ := ch02A1 ((n : ℝ));
    let V : ℝ := Real.sqrt ((ch02ClassG ((25 * (n : ℝ))) / ch02ClassG (((n : ℝ) / 25))));
    let D : ℝ := (V - (1 / V));
    (ch02FReal ((-Real.exp ((-5 * (Real.sqrt ((n : ℝ)) * Real.pi)))))) ≠ 0 ∧
    (ch02ClassG (((n : ℝ) / 25))) ≠ 0 ∧
    (Real.sqrt (5)) ≠ 0 ∧
    ((A1 * V)) ≠ 0 ∧
    (V) ≠ 0 ∧
    0 ≤ ((ch02ClassG ((25 * (n : ℝ))) / ch02ClassG (((n : ℝ) / 25)))) ∧
    (((A1 * V) / Real.sqrt (5)) - (Real.sqrt (5) / (A1 * V))) =
      (((D ^ 3) / Real.sqrt (5)) + (Real.sqrt (5) * D)) := by sorry
end RamanujanLostNotebook.PartI
