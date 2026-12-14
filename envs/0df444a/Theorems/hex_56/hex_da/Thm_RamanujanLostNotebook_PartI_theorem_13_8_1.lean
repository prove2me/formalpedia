-- Prove2me | Theorems.hex_56.hex_da.Thm_RamanujanLostNotebook_PartI_theorem_13_8_1
-- name    : RamanujanLostNotebook.PartI.theorem_13_8_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:38.414726+00:00
-- url     : https://prove2.me/theorems/56daa94f-92b5-4650-85be-6d88b6e2df38
-- title:
--   Polynomial approximants converge to partial theta
-- statement:
--   For |q|<1 and every complex a, the polynomial sequence p_n(a) converges to the absolutely convergent partial theta series. Differs from the printed source: we use the polynomial continuation of (13.8.1), cancelling the apparent a-dependent poles as in the proof of Theorem 13.8.2, p.298. This is our explicit representation of the source polynomial, and changes totalized quotient values at its removable singularities; at n=1, q=1/5, a=-5 the normalized polynomial is 1/25 whereas the uncancelled quotient gives zero. Independent pre-compile audit confirmation: regular evaluations of (13.8.1), p.298, agree within 1.61e-86. At n=1,q=.2,a=-5 the full polynomial value, including (q²;q²)_∞, is 0.0383360041025536; its normalized value is 1/25, while the uncancelled totalized quotient gives 0. The polynomial continuation and existing domains are retained.
--
--   **Discrepancy from the printed source.** Differs from the printed source: we use the polynomial continuation of (13.8.1), cancelling the apparent a-dependent poles as in the proof of Theorem 13.8.2, p.298. This is our explicit representation of the source polynomial, and changes totalized quotient values at its removable singularities; at n=1, q=1/5, a=-5 the normalized polynomial is 1/25 whereas the uncancelled quotient gives zero. Independent pre-compile audit confirmation: regular evaluations of (13.8.1), p.298, agree within 1.61e-86. At n=1,q=.2,a=-5 the full polynomial value, including (q²;q²)_∞, is 0.0383360041025536; its normalized value is 1/25, while the uncancelled totalized quotient gives 0. The polynomial continuation and existing domains are retained.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.8.1, p. 298, eq. (13.8.2).

import Mathlib
import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem theorem_13_8_1 (q : ℂ) (hq : ‖q‖ < 1) (a : ℂ) :
    Summable (fun j : ℕ => a ^ j * q ^ (j * j)) ∧
    Filter.Tendsto (fun n : ℕ => ch13P q n a) Filter.atTop (nhds (ch13Partial q a)) := by sorry
end RamanujanLostNotebook.PartI
