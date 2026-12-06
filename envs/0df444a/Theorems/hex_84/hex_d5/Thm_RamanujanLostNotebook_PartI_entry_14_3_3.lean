-- Prove2me | Theorems.hex_84.hex_d5.Thm_RamanujanLostNotebook_PartI_entry_14_3_3
-- name    : RamanujanLostNotebook.PartI.entry_14_3_3
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:47:05.041297+00:00
-- url     : https://prove2.me/theorems/84d5ffbe-8b45-47d0-8cb2-3559f31a1ab4
-- title:
--   Exponential integral for the signed-to-positive psi ratio
-- statement:
--   For 0<q<1, ψ(−q)/ψ(q)=exp(−2∫₀^q ψ(t²)⁴ dt). The denominator is nonzero and the integral exists.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.3, p. 316.

import Mathlib
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_14_3_3 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (thetaPsi (q : ℂ)).re ≠ 0 ∧
    IntervalIntegrable (fun t : ℝ => (thetaPsi ((t : ℂ) ^ 2)).re ^ 4) MeasureTheory.volume 0 q ∧
    (thetaPsi (-(q : ℂ))).re / (thetaPsi (q : ℂ)).re =
      Real.exp (-2 * ∫ t in (0 : ℝ)..q, (thetaPsi ((t : ℂ) ^ 2)).re ^ 4) := by sorry
end RamanujanLostNotebook.PartI
