-- Prove2me | Theorems.hex_75.hex_dc.Thm_RefractedLevy2010_Bridges_zeroOccupationClock
-- name    : RefractedLevy2010.Bridges.zeroOccupationClock
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:02:14.806365+00:00
-- url     : https://prove2.me/theorems/75dc44ed-7865-5d6c-bdb8-bd10ad2de2d8
-- title:
--   Zero total discounted occupation forces an immediate killing clock
-- statement:
--   The exponential primitive is strictly positive for any nonzero clock, including infinity.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.zeroOccupationClock {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ≥0 → Ω → ℝ) (q : ℝ) (hq : 0 < q) (T : Ω → ℝ≥0∞)
    (hT : Measurable T) (hO : occupation P U q T univ = 0) :
    T =ᵐ[P] 0  := by sorry
