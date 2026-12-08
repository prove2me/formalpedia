-- Prove2me | Theorems.hex_56.hex_f0.Thm_Helfgott_ghatYbook_nonneg_level_book
-- name    : Helfgott.ghatYbook_nonneg_level_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T02:19:19.320084+00:00
-- url     : https://prove2.me/theorems/56f018d5-e399-5bfa-be94-c64203c69349
-- title:
--   Nonnegativity of the level function ghatYbook(x/49, .) on [150000, r2]
-- statement:
--   Component of the layered pointwise envelope for the eta-star sum (book normalisation): nonnegativity of the level function ghatybook(x/49, .) on [150000, r2]. Split out of Helfgott.etaStar_minor_arc_profile_book so each of the four level facts of the layered envelope is tracked separately.
-- source:
--   calr3/ternary-goldbach MinorArcs/LinftyLevels.lean, book normalisation

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem ghatYbook_nonneg_level_book (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (r₂ : ℕ) (h150 : 150000 < r₂)
    (hrange : (r₂ : ℝ) ≤ (x / 49) ^ (1 / 3 : ℝ) / 6)
    (hxy : 2.16e20 * (r₂ : ℝ) ≤ 670 * (x / 49)) :
    (∀ n : ℕ, 150000 ≤ n → n ≤ r₂ → 0 ≤ ghatYbook (x / 49) (n : ℝ)) := by sorry

end Helfgott
