-- Prove2me | Theorems.hex_4a.hex_e6.Thm_RefractedLevy2010_Bridges_discountedUpperAfterEarlierUpper
-- name    : RefractedLevy2010.Bridges.discountedUpperAfterEarlierUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:46:05.79054+00:00
-- url     : https://prove2.me/theorems/4ae66b0d-b0bf-527e-8dab-5f4b11acddd7
-- title:
--   Upper-exit payoff after the earlier upper crossing
-- statement:
--   Split discounting at the earlier upper crossing, including equal finite passage times, and shift both remaining clocks.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.discountedUpperAfterEarlierUpper {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (a b c q : ℝ) (hb : b ≤ a) :
    let H := upper U a ω
    let T := upper U b ω
    let L := lower U c ω
    let V := fun s => U (T.toNNReal+s)
    let hp := upper V a ω
    let lp := lower V c ω
    (if H < L then Real.exp (-q*H.toReal) else 0) =
      (if T < L then Real.exp (-q*T.toReal) * (if hp < lp then Real.exp (-q*hp.toReal) else 0) else 0)  := by sorry
