-- Prove2me | Theorems.hex_c0.hex_d9.Thm_RamanujanLostNotebook_PartI_entry_15_6_2_a
-- name    : RamanujanLostNotebook.PartI.entry_15_6_2_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:22:14.664809+00:00
-- url     : https://prove2.me/theorems/c0d9f449-7db3-43c1-a309-57c960786952
-- title:
--   Evaluation of G at the self-dual nome
-- statement:
--   U(q) is the positive-real Rogers–Ramanujan fraction u(q), represented by its product formula (15.2.14), p.330: q^{1/5}(q;q⁵)_∞(q⁴;q⁵)_∞/((q²;q⁵)_∞(q³;q⁵)_∞). Fractional powers are positive real powers on q>0. No continued-fraction convergence is built into a hypothesis; the book supplies this product equivalence. U(0)=0. F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. λ(q)=q F(q⁵)^6/F(q)^6, (15.6.2), p.342; λ>0 for 0<q<1. G(q)=2√λ(q)(U(q)^5+1/U(q)^5), (15.6.5), p.343. This is the chapter-specific G, unrelated to the Rogers–Ramanujan series rrG. ε=(√5+1)/2, the positive golden ratio used throughout Sections 15.4–15.7. G(e^{-2π/√5})=4ε^{5/2}. Differs from the printed source: The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 2.53e-81. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 2.53e-81. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.6.2, p. 344, eq. (i).

import Mathlib
import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_ea.hex_c5.Def_RamanujanLostNotebook_PartI_ch15_ch15G
import Definitions.hex_04.hex_23.Def_RamanujanLostNotebook_PartI_ch15_ch15Lambda
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem entry_15_6_2_a  :
    ch15G (Real.exp (-2 * Real.pi / Real.sqrt 5)) =
      4 * Real.rpow ch15Epsilon (5 / 2 : ℝ) := by sorry
end RamanujanLostNotebook.PartI
