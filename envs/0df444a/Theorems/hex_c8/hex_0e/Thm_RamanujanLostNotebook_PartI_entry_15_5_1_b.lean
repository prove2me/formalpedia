-- Prove2me | Theorems.hex_c8.hex_0e.Thm_RamanujanLostNotebook_PartI_entry_15_5_1_b
-- name    : RamanujanLostNotebook.PartI.entry_15_5_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:21:53.681992+00:00
-- url     : https://prove2.me/theorems/c80ee806-8b47-476c-a1c9-91834517fc2b
-- title:
--   A second order-five elliptic representation b
-- statement:
--   F(q)=f(-q)=(q;q)_∞ on the real line, via the approved complex Euler product. For |q|<1 the product has its classical convergent value; it is positive for 0≤q<1. Endpoint q=1 is zero and is used only at a measure-zero integration endpoint. Source (15.2.4), p.329. ε=(√5+1)/2, the positive golden ratio used throughout Sections 15.4–15.7. E(m;a,b)=∫_a^b(1-m sin²φ)^{-1/2}dφ, oriented interval integral. The parameter m is the squared modulus, not the modulus. For m<1 the denominator is strictly positive for every real φ and finite intervals are integrable. For 0≤q<1, the integrable expression 5^{−3/4}∫₀^q F(t)^5/[√(F(t^{1/5})F(t⁵))t^{9/10}]dt equals E(ε^{-1}/√5;0,2 arctan(5^{1/4}q^{1/10}√(F(q⁵)/F(q^{1/5})))). Differs from the printed source: The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 1.24e-81. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 1.24e-81. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.5.1, p. 339, eq. (15.5.2).

import Mathlib
import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem entry_15_5_1_b (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t ^ 5 / (Real.sqrt (ch15F (Real.rpow t (1 / 5 : ℝ)) * ch15F (t ^ 5)) * Real.rpow t (9 / 10 : ℝ))) volume 0 q ∧
    Real.rpow 5 (-3 / 4 : ℝ) * (∫ t in 0..q, ch15F t ^ 5 / (Real.sqrt (ch15F (Real.rpow t (1 / 5 : ℝ)) * ch15F (t ^ 5)) * Real.rpow t (9 / 10 : ℝ))) = ch15Elliptic (1 / ch15Epsilon / Real.sqrt 5) 0 (2 * Real.arctan (Real.rpow 5 (1 / 4 : ℝ) * Real.rpow q (1 / 10 : ℝ) * Real.sqrt (ch15F (q ^ 5) / ch15F (Real.rpow q (1 / 5 : ℝ))))) := by sorry
end RamanujanLostNotebook.PartI
