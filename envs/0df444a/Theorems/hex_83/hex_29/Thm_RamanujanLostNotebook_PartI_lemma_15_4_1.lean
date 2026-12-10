-- Prove2me | Theorems.hex_83.hex_29.Thm_RamanujanLostNotebook_PartI_lemma_15_4_1
-- name    : RamanujanLostNotebook.PartI.lemma_15_4_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:21:57.225835+00:00
-- url     : https://prove2.me/theorems/83291068-ff2c-4ae1-9d3a-ea4eb90e5ae8
-- title:
--   Derivative of the Rogers–Ramanujan product
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. U(q) is the positive-real Rogers–Ramanujan fraction u(q), represented by its product formula (15.2.14), p.330: q^{1/5}(q;q⁵)_∞(q⁴;q⁵)_∞/((q²;q⁵)_∞(q³;q⁵)_∞). Fractional powers are positive real powers on q>0. No continued-fraction convergence is built into a hypothesis; the book supplies this product equivalence. U(0)=0. For 0<q<1, U is differentiable with U′(q)=U(q)F(q)^5/(5qF(q⁵)). Differs from the printed source: The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 1.29e-85. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 1.29e-85. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Lemma 15.4.1, p. 334, unnumbered.

import Mathlib
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem lemma_15_4_1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt ch15U (ch15U q / (5 * q) * ch15F q ^ 5 / ch15F (q ^ 5)) q := by sorry
end RamanujanLostNotebook.PartI
