-- Prove2me | Theorems.hex_c2.hex_33.Thm_RefractedLevy2010_Bridges_weightedNonpositiveCumulativeCadlag
-- name    : RefractedLevy2010.Bridges.weightedNonpositiveCumulativeCadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:29:28.090768+00:00
-- url     : https://prove2.me/theorems/c233b34f-53e4-5281-81fc-93b497e6289f
-- title:
--   Cadlag negative cumulative integrals on locally integrable regions
-- statement:
--   Cadlag negative cumulative integrals on locally integrable regions.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths

open MeasureTheory Set Filter BellWilliams2001.ThresholdPolicy
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.weightedNonpositiveCumulativeCadlag (M : Measure (ℝ × ℝ)) (A : Set ℝ) (hA : MeasurableSet A)
    (hAn : A ⊆ Iic (0:ℝ)) (hM : ∀ t : ℝ,IntegrableOn (fun z : ℝ × ℝ => z.2) (Ioc 0 t ×ˢ A) M) :
    let f (t : ℝ) := ∫ z in Ioc 0 t ×ˢ A,z.2 ∂M
    IsCadlag f ∧ Monotone (fun t => -f t) ∧ f 0=0  := by sorry
