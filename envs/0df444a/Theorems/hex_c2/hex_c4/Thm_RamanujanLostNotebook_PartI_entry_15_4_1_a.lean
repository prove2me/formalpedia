-- Prove2me | Theorems.hex_c2.hex_c4.Thm_RamanujanLostNotebook_PartI_entry_15_4_1_a
-- name    : RamanujanLostNotebook.PartI.entry_15_4_1_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:21:54.142036+00:00
-- url     : https://prove2.me/theorems/c2c4f8c5-12bb-4371-ab57-bbafea98f8ee
-- title:
--   Order-five elliptic representation a
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. U(q) is the positive-real Rogers–Ramanujan fraction u(q), represented by its product formula (15.2.14), p.330: q^{1/5}(q;q⁵)_∞(q⁴;q⁵)_∞/((q²;q⁵)_∞(q³;q⁵)_∞). Fractional powers are positive real powers on q>0. No continued-fraction convergence is built into a hypothesis; the book supplies this product equivalence. U(0)=0. ε=(√5+1)/2, the positive golden ratio used throughout Sections 15.4–15.7. E(m;a,b)=∫_a^b(1-m sin²φ)^{-1/2}dφ, oriented interval integral. The parameter m is the squared modulus, not the modulus. For m<1 the denominator is strictly positive for every real φ and finite intervals are integrable. For 0≤q<1, 5^{3/4}∫₀^q F(t)^2F(t⁵)^2/√t dt equals twice E(ε^{-5}5^{-3/2}; arccos((εU(q))^{5/2}), π/2). The improper endpoint is integrable. Differs from the printed source: The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 6.44e-79. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 6.44e-79. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.4.1, p. 333, eq. (15.4.1).

import Mathlib
import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem entry_15_4_1_a (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) volume 0 q ∧
    Real.rpow 5 (3 / 4 : ℝ) * (∫ t in 0..q, ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) = 2 * ch15Elliptic (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) (Real.arccos (Real.rpow (ch15Epsilon * ch15U q) (5 / 2 : ℝ))) (Real.pi / 2) := by sorry
end RamanujanLostNotebook.PartI
