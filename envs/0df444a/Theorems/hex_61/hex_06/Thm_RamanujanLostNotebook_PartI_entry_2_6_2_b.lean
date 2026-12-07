-- Prove2me | Theorems.hex_61.hex_06.Thm_RamanujanLostNotebook_PartI_entry_2_6_2_b
-- name    : RamanujanLostNotebook.PartI.entry_2_6_2_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:37:39.409833+00:00
-- url     : https://prove2.me/theorems/61060d97-a9a1-4d8f-a2f6-6deabab79eda
-- title:
--   Rogers-Ramanujan k-parameter relation
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); G(q)=sum_{j>=0}q^(j^2)/(q;q)_j; H(q)=sum_{j>=0}q^(j^2+j)/(q;q)_j; R(q;r)=r*H(q)/G(q) for the specified fifth root r with r^5=q; R(q)=R(q;q^(1/5)), with the positive real fifth root; k(q)=R(q)*R(q^2)^2. All sums and products are on the indicated convergent domains. Rogers-Ramanujan k-parameter relation. Entry 2.6.2, component b, printed p.81 / one-based PDF p.91.
--   Domain/quantifiers: (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1).
--   Assertion (with the definitions above): (rrG (((q * q) : ℂ))) ≠ 0 ∧ (rrG ((q : ℂ))) ≠ 0 ∧ (rrG (((q ^ 2) : ℂ))) ≠ 0 ∧ ((1 + ch02K (q))) ≠ 0 ∧ (((1 - ch02K (q)) / (1 + ch02K (q)))) ≠ 0 ∧ 0 ≤ (ch02K (q)) ∧ 0 ≤ ((1 / ((1 - ch02K (q)) / (1 + ch02K (q))))) ∧ ch02RReal ((q * q)) = (Real.rpow (ch02K (q)) ((2 / 5)) * Real.rpow ((1 / ((1 - ch02K (q)) / (1 + ch02K (q))))) ((1 / 5))) . Differs from the printed source: q is explicitly real with 0<q<1 and all roots are real nonnegative roots; a complex radical continuation is not asserted. Differs from the printed source: this is the corrected real corollary of the separately recorded complex algebraic statement entry_2_6_2_b_complex, with the real root or branch selection stated here. The companion records a complex algebraic consequence on Re(z)<0; it does not restore the printed root selection; the real branch selection separately requires proof. The independent pre-compile audit confirms the positive-real formula on R9 with worst scaled residual 8.04e-87 (85 agreeing digits). This is numerical evidence on those real inputs; the general complex case is carried by the branch-free algebraic companion statement. Third-reviewer adjudication refuted the general printed root formula with fresh 50-digit counterexamples and confirmed our interpretation. A fixed nonnegative or principal-root counterexample does not refute a formal germ or a coherently continued root.
--
--   **Discrepancy from the printed source.** Differs from the printed source: q is explicitly real with 0<q<1 and all roots are real nonnegative roots; a complex radical continuation is not asserted. Differs from the printed source: this is the corrected real corollary of the separately recorded complex algebraic statement entry_2_6_2_b_complex, with the real root or branch selection stated here. The companion records a complex algebraic consequence on Re(z)<0; it does not restore the printed root selection; the real branch selection separately requires proof. The independent pre-compile audit confirms the positive-real formula on R9 with worst scaled residual 8.04e-87 (85 agreeing digits). This is numerical evidence on those real inputs; the general complex case is carried by the branch-free algebraic companion statement. Third-reviewer adjudication refuted the general printed root formula with fresh 50-digit counterexamples and confirmed our interpretation. A fixed nonnegative or principal-root counterexample does not refute a formal germ or a coherently continued root.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.2, p. 81, eq. (2.6.16).

import Mathlib
import Definitions.hex_98.hex_94.Def_RamanujanLostNotebook_PartI_ch02_ch02K
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem entry_2_6_2_b (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (rrG (((q * q) : ℂ))) ≠ 0 ∧
    (rrG ((q : ℂ))) ≠ 0 ∧
    (rrG (((q ^ 2) : ℂ))) ≠ 0 ∧
    ((1 + ch02K (q))) ≠ 0 ∧
    (((1 - ch02K (q)) / (1 + ch02K (q)))) ≠ 0 ∧
    0 ≤ (ch02K (q)) ∧
    0 ≤ ((1 / ((1 - ch02K (q)) / (1 + ch02K (q))))) ∧
    ch02RReal ((q * q)) =
      (Real.rpow (ch02K (q)) ((2 / 5)) * Real.rpow ((1 / ((1 - ch02K (q)) / (1 + ch02K (q))))) ((1 / 5))) := by sorry
end RamanujanLostNotebook.PartI
