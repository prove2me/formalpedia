-- Prove2me | Theorems.hex_82.hex_3b.Thm_PrimeGap186_euler_log_moment
-- name    : PrimeGap186.euler_log_moment
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:56:08.406834+00:00
-- url     : https://prove2.me/theorems/823bf8ae-4d27-5240-b1db-ce6cf2e4ca14
-- title:
--   Logarithmic moment of the exponential law
-- statement:
--   The logarithm is integrable against the unit exponential law, and its expectation equals the negative Euler–Mascheroni constant.
-- source:
--   Unit probability normalization of the prime gap 186 mission. https://prove2.me/theorems/a957d18b-f7da-5333-9856-bb9a64f1369e . Definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory
open scoped ENNReal
open Set Filter
open scoped Topology

namespace PrimeGap186

theorem euler_log_moment :
    IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, Real.log t * Real.exp (-t)) = -Real.eulerMascheroniConstant := by sorry

end PrimeGap186
