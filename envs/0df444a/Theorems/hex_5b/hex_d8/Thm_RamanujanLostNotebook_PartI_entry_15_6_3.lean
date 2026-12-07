-- Prove2me | Theorems.hex_5b.hex_d8.Thm_RamanujanLostNotebook_PartI_entry_15_6_3
-- name    : RamanujanLostNotebook.PartI.entry_15_6_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:23:36.945753+00:00
-- url     : https://prove2.me/theorems/5bd80562-fb2d-4dda-b2fe-395a06f1db06
-- title:
--   The integral corresponding to U plus its reciprocal
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. U(q) is the positive-real Rogers–Ramanujan fraction u(q), represented by its product formula (15.2.14), p.330: q^{1/5}(q;q⁵)_∞(q⁴;q⁵)_∞/((q²;q⁵)_∞(q³;q⁵)_∞). Fractional powers are positive real powers on q>0. No continued-fraction convergence is built into a hypothesis; the book supplies this product equivalence. U(0)=0. μ(q)=q^{1/5}F(q⁵)/F(q^{1/5}), (15.6.23), p.347; μ>0 for 0<q<1, with positive real fractional powers. There exists one C, independent of q, such that for every 0<q<1 both integrals converge absolutely and U(q)+U(q)^{-1}=[C+5∫₀^q μ(t)^{3/2}F(t)^5/(tF(t⁵))dt+∫_q^1 μ(t)^{-1/2}F(t)^5/(tF(t⁵))dt]/(10√μ(q)). Differs from the printed source: The manuscript supplies only a remark about a corresponding integral, p.347; the full formula and constant are Raghavan’s editorial reconstruction printed as this Entry. The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. Absolute convergence is concluded explicitly. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 4.58e-78. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The manuscript supplies only a remark about a corresponding integral, p.347; the full formula and constant are Raghavan’s editorial reconstruction printed as this Entry. The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. Absolute convergence is concluded explicitly. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 4.58e-78. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.6.3, p. 347, eq. (15.6.24).

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_69.hex_99.Def_RamanujanLostNotebook_PartI_ch15_ch15Mu
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem entry_15_6_3  :
    ∃ c : ℝ, ∀ q : ℝ, 0 < q → q < 1 →
      IntervalIntegrable (fun t : ℝ => Real.rpow (ch15Mu t) (3 / 2 : ℝ) * ch15F t ^ 5 / (t * ch15F (t ^ 5))) volume 0 q ∧ IntervalIntegrable (fun t : ℝ => Real.rpow (ch15Mu t) (-1 / 2 : ℝ) * ch15F t ^ 5 / (t * ch15F (t ^ 5))) volume q 1 ∧
      ch15U q + 1 / ch15U q =
        1 / (10 * Real.sqrt (ch15Mu q)) *
          (c + 5 * (∫ t in 0..q, Real.rpow (ch15Mu t) (3 / 2 : ℝ) * ch15F t ^ 5 / (t * ch15F (t ^ 5))) + (∫ t in q..1, Real.rpow (ch15Mu t) (-1 / 2 : ℝ) * ch15F t ^ 5 / (t * ch15F (t ^ 5)))) := by sorry
end RamanujanLostNotebook.PartI
