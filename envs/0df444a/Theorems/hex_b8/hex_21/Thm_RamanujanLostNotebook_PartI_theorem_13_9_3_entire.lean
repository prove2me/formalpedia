-- Prove2me | Theorems.hex_b8.hex_21.Thm_RamanujanLostNotebook_PartI_theorem_13_9_3_entire
-- name    : RamanujanLostNotebook.PartI.theorem_13_9_3_entire
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T10:46:27.354187+00:00
-- url     : https://prove2.me/theorems/b8214b3d-d0e0-4b71-8f13-a8b1c1441a2e
-- title:
--   Partial theta is entire
-- statement:
--   For 0<q<1/4, the partial theta series is summable for every complex a and defines an entire function.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.9.3, p. 304.

import Mathlib
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial

namespace RamanujanLostNotebook.PartI
theorem theorem_13_9_3_entire (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    Differentiable ℂ (ch13Partial (q : ℂ)) ∧
    (∀ a : ℂ, Summable (fun n : ℕ => a ^ n * (q : ℂ) ^ (n * n))) := by sorry
end RamanujanLostNotebook.PartI
