-- Prove2me | Theorems.hex_a0.hex_72.Thm_RamanujanLostNotebook_PartI_entry_4_3_2_b
-- name    : RamanujanLostNotebook.PartI.entry_4_3_2_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:35.452986+00:00
-- url     : https://prove2.me/theorems/a072fe89-224f-49ef-b666-98d7f1417f9b
-- title:
--   Odd u coefficients as a product
-- statement:
--   Define C(q)=∏_{k≥0}(1−q^{5k+2})(1−q^{5k+3})/((1−q^{5k+1})(1−q^{5k+4})); let v_n and u_n be the integer Taylor coefficients of C and 1/C respectively. For complex |q|<1, ∑_{n≥0}u_{2n+1}q^n=−(q¹⁰;q¹⁰)_∞/((−q^2;q⁵)_∞(−q^3;q⁵)_∞φ(−q⁵)), where φ(z)=∑_{t∈ℤ}z^{t²}. The series converges absolutely and the denominator is nonzero. Differs from the printed source: Equation (4.3.12), p.116, prints a positive quotient; we insert a minus sign. The coefficient u_1=−1 already contradicts the printed constant term. At q=0.2 the left side is −0.9545033318500303804813137 and the printed right side is +0.9545033318500303804813137. This is our correction; agreement at three q values and through degree 30 is numerical/finite evidence, not a proof. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 3.88938454866e-61; finite numerical evidence, not a proof. All 31 coefficients through degree 30 also agree by the revision’s exact rational calculation.
--
--   **Discrepancy from the printed source.** Equation (4.3.12), p.116, prints a positive quotient; we insert a minus sign. The coefficient u_1=−1 already contradicts the printed constant term. At q=0.2 the left side is −0.9545033318500303804813137 and the printed right side is +0.9545033318500303804813137. This is our correction; agreement at three q values and through degree 30 is numerical/finite evidence, not a proof. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 3.88938454866e-61; finite numerical evidence, not a proof. All 31 coefficients through degree 30 also agree by the revision’s exact rational calculation.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.3.2, p. 116, eq. (4.3.12).

import Mathlib
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_4_3_2_b (q : ℂ) (hq : ‖q‖ < 1) :
    (qPochInf (-(q ^ 2)) (q ^ 5) * qPochInf (-(q ^ 3)) (q ^ 5) * thetaPhi (-(q ^ 5))) ≠ 0 ∧
    HasSum (fun n : ℕ => (ch04U (2 * n + 1) : ℂ) * q ^ n)
      (-(eulerF (q ^ 10) / (qPochInf (-(q ^ 2)) (q ^ 5) * qPochInf (-(q ^ 3)) (q ^ 5) * thetaPhi (-(q ^ 5))))) := by sorry
end RamanujanLostNotebook.PartI
