-- Prove2me | Theorems.hex_b8.hex_ad.Thm_Helfgott_regionL_book
-- name    : Helfgott.regionL_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:11:04.44808+00:00
-- url     : https://prove2.me/theorems/b8adcd4e-4cdd-51a7-9d9d-c3dc1432de50
-- title:
--   Leaf premise for prop_12_2_4_book: regionL
-- statement:
--   Direct premise of Helfgott Prop 12.2.4 (book normalisation), from LSQuot sources: regionL.
-- source:
--   calr3/ternary-goldbach MinorArcs, theorem regionL.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem regionL_book {Q Q₀ : ℝ} (hQ : 20000 * Q₀ ≤ Q) (hQ₀ : 1e5 ≤ Q₀)
    (hρ : Real.log Q₀ ≤ 0.6 * Real.log Q) {q : ℕ} (hq : 1 ≤ q) {s : ℝ} (hs : 1 ≤ s)
    (hR : 1 ≤ Q₀ / (s * q)) (hlam : lamQ q ≤ Q₀ / (s * q)) :
    Gq q (Q₀ / (s * q)) ≤ (Real.log Q₀ + 1.36) / (Real.log Q + cE) * Gq q (Q / (s * q)) := by sorry

end Helfgott
