-- Prove2me | Theorems.hex_81.hex_dd.Thm_RamanujanLostNotebook_PartI_entry_14_3_1
-- name    : RamanujanLostNotebook.PartI.entry_14_3_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T02:47:45.851552+00:00
-- url     : https://prove2.me/theorems/81dd3239-9ecd-47ae-b3ac-2c0468fd72b3
-- title:
--   Exponential integral for the phi ratio
-- statement:
--   For 0<q<1, φ(−q³)/φ(−q)=exp(2∫₀^q ψ(t)²ψ(t³)² dt). The denominator is nonzero and the integral exists.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 14, Entry 14.3.1, p. 314.

import Mathlib
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
open scoped BigOperators

namespace RamanujanLostNotebook.PartI
theorem entry_14_3_1 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (thetaPhi (-(q : ℂ))).re ≠ 0 ∧
    IntervalIntegrable (fun t : ℝ => (thetaPsi (t : ℂ)).re ^ 2 * (thetaPsi ((t : ℂ) ^ 3)).re ^ 2) MeasureTheory.volume 0 q ∧
    (thetaPhi (-(q : ℂ) ^ 3)).re / (thetaPhi (-(q : ℂ))).re =
      Real.exp (2 * ∫ t in (0 : ℝ)..q, (thetaPsi (t : ℂ)).re ^ 2 * (thetaPsi ((t : ℂ) ^ 3)).re ^ 2) := by sorry
end RamanujanLostNotebook.PartI
