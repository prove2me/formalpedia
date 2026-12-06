-- Prove2me | Theorems.hex_c9.hex_65.Thm_RamanujanLostNotebook_PartI_entry_2_6_1_b
-- name    : RamanujanLostNotebook.PartI.entry_2_6_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:38:13.169027+00:00
-- url     : https://prove2.me/theorems/c965b4ad-81ff-4bea-b1ec-64731e591149
-- title:
--   Radical evaluation from t2
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); (a;q)_infinity=prod_{k>=0}(1-a*q^k); F(q)=(q;q)_infinity, representing the book f(-q); chi(q)=(-q;q^2)_infinity; G(q)=sum_{j>=0}q^(j^2)/(q;q)_j; H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; R(q;r)=r*H(q)/G(q) for the specified fifth root r with r^5=q; R(q)=R(q;q^(1/5)), with the positive real fifth root; t2(z)=exp(z/5)*chi(-exp(z/5))/chi(-exp(5*z)); Branch 2(q)=+1 for q<=exp(-pi*sqrt(2)) and -1 otherwise. All sums and products are on the indicated convergent domains. Radical evaluation from t2. Entry 2.6.1, component b, printed p.79 / one-based PDF p.89.
--   Domain/quantifiers: (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1).
--   Assertion (with the definitions above): let t : ℝ := (ch02T2 (((Real.log q : ℝ) : ℂ))).re; let a : ℝ := ((Real.sqrt (5) + 1) / 2); let b : ℝ := ((Real.sqrt (5) - 1) / 2); let v : ℝ := Real.sqrt ((1 - t)); let A : ℝ := Real.sqrt ((((1 - t) * ((1 + (t * a)) ^ 2)) - ((4 * t) * a))); let B : ℝ := Real.sqrt ((((1 - t) * ((1 - (t * b)) ^ 2)) + ((4 * t) * b))); (rrG (((q * q) : ℂ))) ≠ 0 ∧ (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧ (((4 * t) * t)) ≠ 0 ∧ 0 ≤ ((1 - t)) ∧ 0 ≤ ((((1 - t) * ((1 + (t * a)) ^ 2)) - ((4 * t) * a))) ∧ 0 ≤ ((((1 - t) * ((1 - (t * b)) ^ 2)) + ((4 * t) * b))) ∧ ch02RReal ((q * q)) = (((((1 - (t * a)) * v) - (ch02Branch2 (q) * A)) * (((-(1 + (t * b))) * v) + B)) / ((4 * t) * t)) . Differs from the printed source: the radical branch is multiplied by +1 for q<=exp(-pi*sqrt(2)) and by -1 above it, throughout real 0<q<1. The fixed printed branch fails beyond that point. This branch correction is ours, supported by numerical evidence, not a proof; complex radical continuation is not asserted. The first radical is subtracted below the switch and added above it. Differs from the printed source: this is the corrected real corollary of the separately recorded complex algebraic statement entry_2_6_1_b_complex, with the real root or branch selection stated here. The companion records a complex algebraic consequence on Re(z)<0; it does not restore the printed root selection; the real branch selection separately requires proof. At q=0.5 the audit confirms R(q^2)=0.613398898577848725 against the fixed printed branch 0.0000112959821209695. Audit and author checks are numerical evidence, not a proof. The independent pre-compile audit reports printed/corrected worst scaled residuals 6.18e-1/7.12e-72 (71 agreeing digits) on R9. Third-reviewer adjudication refuted the general printed root formula with fresh 50-digit counterexamples and confirmed our interpretation. A fixed nonnegative or principal-root counterexample does not refute a formal germ or a coherently continued root.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the radical branch is multiplied by +1 for q<=exp(-pi*sqrt(2)) and by -1 above it, throughout real 0<q<1. The fixed printed branch fails beyond that point. This branch correction is ours, supported by numerical evidence, not a proof; complex radical continuation is not asserted. The first radical is subtracted below the switch and added above it. Differs from the printed source: this is the corrected real corollary of the separately recorded complex algebraic statement entry_2_6_1_b_complex, with the real root or branch selection stated here. The companion records a complex algebraic consequence on Re(z)<0; it does not restore the printed root selection; the real branch selection separately requires proof. At q=0.5 the audit confirms R(q^2)=0.613398898577848725 against the fixed printed branch 0.0000112959821209695. Audit and author checks are numerical evidence, not a proof. The independent pre-compile audit reports printed/corrected worst scaled residuals 6.18e-1/7.12e-72 (71 agreeing digits) on R9. Third-reviewer adjudication refuted the general printed root formula with fresh 50-digit counterexamples and confirmed our interpretation. A fixed nonnegative or principal-root counterexample does not refute a formal germ or a coherently continued root.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.1, p. 79.

import Mathlib
import Definitions.hex_a3.hex_33.Def_RamanujanLostNotebook_PartI_ch02_ch02Branch2
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal
import Definitions.hex_59.hex_91.Def_RamanujanLostNotebook_PartI_ch02_ch02T2
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

namespace RamanujanLostNotebook.PartI
theorem entry_2_6_1_b (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let t : ℝ := (ch02T2 (((Real.log q : ℝ) : ℂ))).re;
    let a : ℝ := ((Real.sqrt (5) + 1) / 2);
    let b : ℝ := ((Real.sqrt (5) - 1) / 2);
    let v : ℝ := Real.sqrt ((1 - t));
    let A : ℝ := Real.sqrt ((((1 - t) * ((1 + (t * a)) ^ 2)) - ((4 * t) * a)));
    let B : ℝ := Real.sqrt ((((1 - t) * ((1 - (t * b)) ^ 2)) + ((4 * t) * b)));
    (rrG (((q * q) : ℂ))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    (((4 * t) * t)) ≠ 0 ∧
    0 ≤ ((1 - t)) ∧
    0 ≤ ((((1 - t) * ((1 + (t * a)) ^ 2)) - ((4 * t) * a))) ∧
    0 ≤ ((((1 - t) * ((1 - (t * b)) ^ 2)) + ((4 * t) * b))) ∧
    ch02RReal ((q * q)) =
      (((((1 - (t * a)) * v) - (ch02Branch2 (q) * A)) * (((-(1 + (t * b))) * v) + B)) / ((4 * t) * t)) := by sorry
end RamanujanLostNotebook.PartI
