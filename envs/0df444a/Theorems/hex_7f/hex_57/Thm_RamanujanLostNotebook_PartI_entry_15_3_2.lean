-- Prove2me | Theorems.hex_7f.hex_57.Thm_RamanujanLostNotebook_PartI_entry_15_3_2
-- name    : RamanujanLostNotebook.PartI.entry_15_3_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:21:57.301869+00:00
-- url     : https://prove2.me/theorems/7f579089-524a-4d7d-8e79-d9a5a87a2e32
-- title:
--   A logarithmic antiderivative of a theta quotient
-- statement:
--   Psi(q)=ψ(q)=∑_{n≥0}q^{n(n+1)/2}, the real restriction of the approved theta series, (15.2.3), p.328. The series converges absolutely for |q|<1. U(q) is the positive-real Rogers–Ramanujan fraction u(q), represented by its product formula (15.2.14), p.330: q^{1/5}(q;q⁵)_∞(q⁴;q⁵)_∞/((q²;q⁵)_∞(q³;q⁵)_∞). Fractional powers are positive real powers on q>0. No continued-fraction convergence is built into a hypothesis; the book supplies this product equivalence. U(0)=0. For 0<q<1, the derivative of log(U(q)^2 U(q²)^3)+√5 log((1+(√5−2)U(q)U(q²)^2)/(1−(√5+2)U(q)U(q²)^2)) equals (8/5)ψ(q)^5/(qψ(q⁵)). Differs from the printed source: The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. The indefinite integral is encoded as HasDerivAt of its displayed primitive; no integration constant is selected. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 2.67e-81. This is numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The real domain and the positive real roots are explicit; the source leaves them implicit. Infinite-product denominators cannot vanish inside 0<q<1. The continued fraction u is represented by the book’s equivalent product (15.2.14), with its positive real fifth root. The indefinite integral is encoded as HasDerivAt of its displayed primitive; no integration constant is selected. Independent pre-compile audit (80-digit working precision) confirms this source interpretation; its normalized residual for the retained formula is 2.67e-81. This is numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.3.2, p. 331, eq. (15.3.3).

import Mathlib
import Definitions.hex_eb.hex_22.Def_RamanujanLostNotebook_PartI_ch15_ch15Psi
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
open MeasureTheory

namespace RamanujanLostNotebook.PartI
theorem entry_15_3_2 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (fun t : ℝ => Real.log (ch15U t ^ 2 * ch15U (t ^ 2) ^ 3) +
      Real.sqrt 5 * Real.log ((1 + (Real.sqrt 5 - 2) * ch15U t * ch15U (t ^ 2) ^ 2) /
        (1 - (Real.sqrt 5 + 2) * ch15U t * ch15U (t ^ 2) ^ 2)))
      ((8 / 5 : ℝ) * ch15Psi q ^ 5 / (q * ch15Psi (q ^ 5))) q := by sorry
end RamanujanLostNotebook.PartI
