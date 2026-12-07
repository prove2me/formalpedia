-- Prove2me | Theorems.hex_db.hex_2e.Thm_RamanujanLostNotebook_PartI_entry_2_6_2_d
-- name    : RamanujanLostNotebook.PartI.entry_2_6_2_d
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:39:19.151568+00:00
-- url     : https://prove2.me/theorems/db2e4b29-89f8-476e-a9a9-215db3ff496c
-- title:
--   Radical evaluation of the k-parameter
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); (a;q)_infinity=prod_{k>=0}(1-a*q^k); F(q)=(q;q)_infinity, representing the book f(-q); chi(q)=(-q;q^2)_infinity; G(q)=sum_{j>=0}q^(j^2)/(q;q)_j; H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; R(q;r)=r*H(q)/G(q) for the specified fifth root r with r^5=q; R(q)=R(q;q^(1/5)), with the positive real fifth root; t1(z)=exp(z/6)*chi(-exp(z))/chi(-exp(5*z)); k(q)=R(q)*R(q^2)^2; Branch 1(q)=+1 for q<=exp(-pi*sqrt(2/5)) and -1 otherwise. All sums and products are on the indicated convergent domains. Radical evaluation of the k-parameter. Entry 2.6.2, component d, printed p.81 / one-based PDF p.91.
--   Domain/quantifiers: (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1).
--   Assertion (with the definitions above): let t : ℝ := (ch02T1 (((Real.log q : ℝ) : ℂ))).re; let a : ℝ := ((Real.sqrt (5) + 1) / 2); let b : ℝ := ((Real.sqrt (5) - 1) / 2); (rrG ((q : ℂ))) ≠ 0 ∧ (rrG (((q ^ 2) : ℂ))) ≠ 0 ∧ ((1 + ch02K (q))) ≠ 0 ∧ (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧ 0 ≤ (((a ^ 6) - (t ^ 6))) ∧ 0 ≤ ((1 - (t ^ 6))) ∧ 0 ≤ (((b ^ 6) - (t ^ 6))) ∧ ((1 - ch02K (q)) / (1 + ch02K (q))) = (((Real.sqrt (((a ^ 6) - (t ^ 6))) - Real.sqrt ((1 - (t ^ 6)))) * ((ch02Branch1 (q) * Real.sqrt (((b ^ 6) - (t ^ 6)))) + Real.sqrt ((1 - (t ^ 6))))) / 4) . Differs from the printed source: the positive radical branch is multiplied by +1 for q<=exp(-pi*sqrt(2/5)) and by -1 above it, throughout 0<q<1. The fixed printed sign fails at q=0.5 ((1-k)/(1+k)=0.622672646907188630 versus 0.993323133151225315). This branch correction is ours, supported by numerical evidence, not a proof; complex radical continuation is not asserted. Here the same sign governs the radicals in (2.6.17)-(2.6.18); the corrected expressions agree numerically across the switch. Differs from the printed source: this is the corrected real corollary of the separately recorded complex algebraic statement entry_2_6_2_d_complex, with the real root or branch selection stated here. The companion records a complex algebraic consequence on Re(z)<0; it does not restore the printed root selection; the real branch selection separately requires proof. At q=0.5 the audit confirms (1-k)/(1+k)=0.622672646907188630 against the fixed printed branch 0.993323133151225315. Audit and author checks are numerical evidence, not a proof. The independent pre-compile audit reports printed/corrected worst scaled residuals 3.82e-1/3.03e-81 (80 agreeing digits) on R9. Third-reviewer adjudication refuted the general printed root formula with fresh 50-digit counterexamples and confirmed our interpretation. A fixed nonnegative or principal-root counterexample does not refute a formal germ or a coherently continued root.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the positive radical branch is multiplied by +1 for q<=exp(-pi*sqrt(2/5)) and by -1 above it, throughout 0<q<1. The fixed printed sign fails at q=0.5 ((1-k)/(1+k)=0.622672646907188630 versus 0.993323133151225315). This branch correction is ours, supported by numerical evidence, not a proof; complex radical continuation is not asserted. Here the same sign governs the radicals in (2.6.17)-(2.6.18); the corrected expressions agree numerically across the switch. Differs from the printed source: this is the corrected real corollary of the separately recorded complex algebraic statement entry_2_6_2_d_complex, with the real root or branch selection stated here. The companion records a complex algebraic consequence on Re(z)<0; it does not restore the printed root selection; the real branch selection separately requires proof. At q=0.5 the audit confirms (1-k)/(1+k)=0.622672646907188630 against the fixed printed branch 0.993323133151225315. Audit and author checks are numerical evidence, not a proof. The independent pre-compile audit reports printed/corrected worst scaled residuals 3.82e-1/3.03e-81 (80 agreeing digits) on R9. Third-reviewer adjudication refuted the general printed root formula with fresh 50-digit counterexamples and confirmed our interpretation. A fixed nonnegative or principal-root counterexample does not refute a formal germ or a coherently continued root.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.2, p. 81, eq. (2.6.18).

import Mathlib
import Definitions.hex_38.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02Branch1
import Definitions.hex_98.hex_94.Def_RamanujanLostNotebook_PartI_ch02_ch02K
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi

namespace RamanujanLostNotebook.PartI
theorem entry_2_6_2_d (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let t : ℝ := (ch02T1 (((Real.log q : ℝ) : ℂ))).re;
    let a : ℝ := ((Real.sqrt (5) + 1) / 2);
    let b : ℝ := ((Real.sqrt (5) - 1) / 2);
    (rrG ((q : ℂ))) ≠ 0 ∧
    (rrG (((q ^ 2) : ℂ))) ≠ 0 ∧
    ((1 + ch02K (q))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    0 ≤ (((a ^ 6) - (t ^ 6))) ∧
    0 ≤ ((1 - (t ^ 6))) ∧
    0 ≤ (((b ^ 6) - (t ^ 6))) ∧
    ((1 - ch02K (q)) / (1 + ch02K (q))) =
      (((Real.sqrt (((a ^ 6) - (t ^ 6))) - Real.sqrt ((1 - (t ^ 6)))) * ((ch02Branch1 (q) * Real.sqrt (((b ^ 6) - (t ^ 6)))) + Real.sqrt ((1 - (t ^ 6))))) / 4) := by sorry
end RamanujanLostNotebook.PartI
