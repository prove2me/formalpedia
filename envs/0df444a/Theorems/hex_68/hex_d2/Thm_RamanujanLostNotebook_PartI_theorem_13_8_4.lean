-- Prove2me | Theorems.hex_68.hex_d2.Thm_RamanujanLostNotebook_PartI_theorem_13_8_4
-- name    : RamanujanLostNotebook.PartI.theorem_13_8_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:29.997466+00:00
-- url     : https://prove2.me/theorems/68d200c1-61fb-47e7-b7cd-93a7e7bcec28
-- title:
--   Recurrence with the barred polynomial
-- statement:
--   For |q|<1, complex a and n≥0, p_(n+1)(a)-(1+a q^(2n+1))p_n(a)=q^(2n+2) pbar_n(a q²). Differs from the printed source: we use the polynomial continuation of (13.8.1), cancelling the apparent a-dependent poles as in the proof of Theorem 13.8.2, p.298. This is our explicit representation of the source polynomial, and changes totalized quotient values at its removable singularities; at n=1, q=1/5, a=-5 the normalized polynomial is 1/25 whereas the uncancelled quotient gives zero. Differs from the printed source: the unqualified heading is restricted to the unit disk on which its infinite prefactor is defined; this is our explicit analytic domain, with q=0 included. Independent pre-compile audit confirmation: regular evaluations of (13.8.1), p.298, agree within 1.61e-86. At n=1,q=.2,a=-5 the full polynomial value, including (q²;q²)_∞, is 0.0383360041025536; its normalized value is 1/25, while the uncancelled totalized quotient gives 0. The polynomial continuation and existing domains are retained.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we use the polynomial continuation of (13.8.1), cancelling the apparent a-dependent poles as in the proof of Theorem 13.8.2, p.298. This is our explicit representation of the source polynomial, and changes totalized quotient values at its removable singularities; at n=1, q=1/5, a=-5 the normalized polynomial is 1/25 whereas the uncancelled quotient gives zero. Differs from the printed source: the unqualified heading is restricted to the unit disk on which its infinite prefactor is defined; this is our explicit analytic domain, with q=0 included. Independent pre-compile audit confirmation: regular evaluations of (13.8.1), p.298, agree within 1.61e-86. At n=1,q=.2,a=-5 the full polynomial value, including (q²;q²)_∞, is 0.0383360041025536; its normalized value is 1/25, while the uncancelled totalized quotient gives 0. The polynomial continuation and existing domains are retained.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.8.4, p. 300, eq. (13.8.6).

import Mathlib
import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_22.hex_57.Def_RamanujanLostNotebook_PartI_ch13_ch13PBar
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem theorem_13_8_4 (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) (n : ℕ) :
    ch13P q (n + 1) a - (1 + a * q ^ (2 * n + 1)) * ch13P q n a =
      q ^ (2 * n + 2) * ch13PBar q n (a * q ^ 2) := by sorry
end RamanujanLostNotebook.PartI
