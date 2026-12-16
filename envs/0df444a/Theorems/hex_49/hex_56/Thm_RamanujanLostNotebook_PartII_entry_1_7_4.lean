-- Prove2me | Theorems.hex_49.hex_56.Thm_RamanujanLostNotebook_PartII_entry_1_7_4
-- name    : RamanujanLostNotebook.PartII.entry_1_7_4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T11:49:07.63327+00:00
-- url     : https://prove2.me/theorems/4956bbc1-0ae6-4908-b25a-67fabf9bb8f6
-- title:
--   A phi quotient from a triangular series
-- statement:
--   All analytic parameters are complex. Entry 1.7.4 (printed p. 31, lost notebook p. 34). For `‖q‖ < 1`, `Σ_{n≥0} (-1; q^2)_n q^{n(n+1)/2} / ((q; q)_n (q; q^2)_n) = φ(-q^4) / φ(-q)`, with `φ(-q) = thetaPhi (-q)` as in (1.4.9), so `φ(-q^4)` is `thetaPhi (-(q ^ 4))`. Summability of the series is part of the conclusion; `φ(-q) ≠ 0` for `‖q‖ < 1` by its product form, so no hypothesis is added.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.4, p. 31, unnumbered display.

import Mathlib
import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi

namespace RamanujanLostNotebook.PartII
theorem entry_1_7_4 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-1) (q ^ 2) n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch q (q ^ 2) n)) ∧
    (∑' n : ℕ, qPoch (-1) (q ^ 2) n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch q (q ^ 2) n)) =
      thetaPhi (-(q ^ 4)) / thetaPhi (-q) := by sorry
end RamanujanLostNotebook.PartII
