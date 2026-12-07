-- Prove2me | Theorems.hex_bb.hex_e0.Thm_RamanujanLostNotebook_PartI_entry_15_6_1
-- name    : RamanujanLostNotebook.PartI.entry_15_6_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:21:54.576344+00:00
-- url     : https://prove2.me/theorems/bbe0f134-7ef0-4fa9-8a56-6797d1ea9490
-- title:
--   A single constant for the fifth-power fraction
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. U(q) is the positive-real Rogers–Ramanujan fraction u(q), represented by its product formula (15.2.14), p.330: q^{1/5}(q;q⁵)_∞(q⁴;q⁵)_∞/((q²;q⁵)_∞(q³;q⁵)_∞). Fractional powers are positive real powers on q>0. No continued-fraction convergence is built into a hypothesis; the book supplies this product equivalence. U(0)=0. There exists one real C, independent of q, such that for every 0<q<1 both displayed integrals converge absolutely and U(q)^5+U(q)^{-5}=F(q)^3/(2√q F(q⁵)^3)·[C+∫_q^1 F(t)^8/(F(t⁵)^4 t^{3/2})dt+125∫₀^q F(t⁵)^8√t/F(t)^4dt]. Differs from the printed source: The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. Convergence of the integrals at 0 and 1 is explicitly part of the conclusion rather than a premise. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 5.06e-79. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. Convergence of the integrals at 0 and 1 is explicitly part of the conclusion rather than a premise. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 5.06e-79. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.6.1, p. 342, eq. (15.6.1).

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem entry_15_6_1  :
    ∃ c : ℝ, ∀ q : ℝ, 0 < q → q < 1 →
      IntervalIntegrable (fun t : ℝ => ch15F t ^ 8 / (ch15F (t ^ 5) ^ 4 * Real.rpow t (3 / 2 : ℝ))) volume q 1 ∧ IntervalIntegrable (fun t : ℝ => ch15F (t ^ 5) ^ 8 / ch15F t ^ 4 * Real.sqrt t) volume 0 q ∧
      ch15U q ^ 5 + 1 / ch15U q ^ 5 =
        ch15F q ^ 3 / (2 * Real.sqrt q * ch15F (q ^ 5) ^ 3) *
          (c + (∫ t in q..1, ch15F t ^ 8 / (ch15F (t ^ 5) ^ 4 * Real.rpow t (3 / 2 : ℝ))) + 125 * (∫ t in 0..q, ch15F (t ^ 5) ^ 8 / ch15F t ^ 4 * Real.sqrt t)) := by sorry
end RamanujanLostNotebook.PartI
