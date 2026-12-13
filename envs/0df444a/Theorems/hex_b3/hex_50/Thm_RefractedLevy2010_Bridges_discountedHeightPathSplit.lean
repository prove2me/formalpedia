-- Prove2me | Theorems.hex_b3.hex_50.Thm_RefractedLevy2010_Bridges_discountedHeightPathSplit
-- name    : RefractedLevy2010.Bridges.discountedHeightPathSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:16.92143+00:00
-- url     : https://prove2.me/theorems/b35095fc-ab69-55c8-bc88-3c020d824250
-- title:
--   Pathwise discounted upper-exit restart at an inner lower boundary
-- statement:
--   Split at the inner exit. A finite tie is impossible and discount factors multiply after translating the remaining clocks.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.discountedHeightPathSplit {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (a b c q : ℝ) (hb : b ≤ c) (hca : c < a)
    (hc0 : c ≤ U 0 ω) (ha0 : U 0 ω ≤ a) :
    let H := upper U a ω
    let T := lower U c ω
    let L := lower U b ω
    let V := fun s => U (T.toNNReal+s)
    let hp := upper V a ω
    let lp := lower V b ω
    (if H < L then Real.exp (-q*H.toReal) else 0) =
      (if H < T then Real.exp (-q*H.toReal) else 0) +
      (if T < H then Real.exp (-q*T.toReal) * (if hp < lp then Real.exp (-q*hp.toReal) else 0) else 0)  := by sorry
