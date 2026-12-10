-- Prove2me | Theorems.hex_a4.hex_b6.Thm_RamanujanLostNotebook_PartI_theorem_2_5_1_d
-- name    : RamanujanLostNotebook.PartI.theorem_2_5_1_d
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:40:32.232668+00:00
-- url     : https://prove2.me/theorems/a4b6076f-9fb1-4188-9a33-2ee3aa312b5c
-- title:
--   Real radical branch for the theta ratio
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); (a;q)_infinity=prod_{k>=0}(1-a*q^k); phi(q)=sum_{j in Z}q^(j^2); F(q)=(q;q)_infinity, representing the book f(-q); chi(q)=(-q;q^2)_infinity; t2(z)=exp(z/5)*chi(-exp(z/5))/chi(-exp(5*z)); s2(z)=phi(-exp(z/5))/phi(-exp(5*z)); Branch 2(q)=+1 for q<=exp(-pi*sqrt(2)) and -1 otherwise. All sums and products are on the indicated convergent domains. Real radical branch for the theta ratio. Theorem 2.5.1, component d, printed p.77 / one-based PDF p.87.
--   Domain/quantifiers: (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1).
--   Assertion (with the definitions above): let t : ℝ := (ch02T2 (((Real.log q : ℝ) : ℂ))).re; let s : ℝ := (ch02S2 (((Real.log q : ℝ) : ℂ))).re; (thetaPhi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧ (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧ 0 ≤ (((((1 - (4 * t)) - (10 * (t ^ 3))) - (4 * (t ^ 5))) + (t ^ 6))) ∧ s = (((((1 - (2 * t)) - ((2 * t) * t)) + (t ^ 3)) + (ch02Branch2 (q) * Real.sqrt (((((1 - (4 * t)) - (10 * (t ^ 3))) - (4 * (t ^ 5))) + (t ^ 6))))) / 2) . Differs from the printed source: the radical branch is multiplied by +1 for q<=exp(-pi*sqrt(2)) and by -1 above it, throughout real 0<q<1. The fixed printed branch fails beyond that point. This branch correction is ours, supported by numerical evidence, not a proof; complex radical continuation is not asserted. Differs from the printed source: this is the corrected real corollary of the separately recorded complex algebraic statement theorem_2_5_1_d_complex, with the real root or branch selection stated here. The companion records a complex algebraic consequence on Re(z)<0; it does not restore the printed root selection; the real branch selection separately requires proof. At q=0.5 the audit confirms s2=1.89190266046869297e-7 against the fixed printed branch 0.993278101082800942. Audit and author checks are numerical evidence, not a proof. The independent pre-compile audit reports printed/corrected worst scaled residuals 1.000/1.50e-80 (79 agreeing digits) on R9. Third-reviewer adjudication refuted the general printed root formula with fresh 50-digit counterexamples and confirmed our interpretation. A fixed nonnegative or principal-root counterexample does not refute a formal germ or a coherently continued root.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the radical branch is multiplied by +1 for q<=exp(-pi*sqrt(2)) and by -1 above it, throughout real 0<q<1. The fixed printed branch fails beyond that point. This branch correction is ours, supported by numerical evidence, not a proof; complex radical continuation is not asserted. Differs from the printed source: this is the corrected real corollary of the separately recorded complex algebraic statement theorem_2_5_1_d_complex, with the real root or branch selection stated here. The companion records a complex algebraic consequence on Re(z)<0; it does not restore the printed root selection; the real branch selection separately requires proof. At q=0.5 the audit confirms s2=1.89190266046869297e-7 against the fixed printed branch 0.993278101082800942. Audit and author checks are numerical evidence, not a proof. The independent pre-compile audit reports printed/corrected worst scaled residuals 1.000/1.50e-80 (79 agreeing digits) on R9. Third-reviewer adjudication refuted the general printed root formula with fresh 50-digit counterexamples and confirmed our interpretation. A fixed nonnegative or principal-root counterexample does not refute a formal germ or a coherently continued root.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Theorem 2.5.1, p. 77.

import Mathlib
import Definitions.hex_a3.hex_33.Def_RamanujanLostNotebook_PartI_ch02_ch02Branch2
import Definitions.hex_df.hex_95.Def_RamanujanLostNotebook_PartI_ch02_ch02S2
import Definitions.hex_59.hex_91.Def_RamanujanLostNotebook_PartI_ch02_ch02T2
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem theorem_2_5_1_d (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let t : ℝ := (ch02T2 (((Real.log q : ℝ) : ℂ))).re;
    let s : ℝ := (ch02S2 (((Real.log q : ℝ) : ℂ))).re;
    (thetaPhi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    0 ≤ (((((1 - (4 * t)) - (10 * (t ^ 3))) - (4 * (t ^ 5))) + (t ^ 6))) ∧
    s =
      (((((1 - (2 * t)) - ((2 * t) * t)) + (t ^ 3)) + (ch02Branch2 (q) * Real.sqrt (((((1 - (4 * t)) - (10 * (t ^ 3))) - (4 * (t ^ 5))) + (t ^ 6))))) / 2) := by sorry
end RamanujanLostNotebook.PartI
