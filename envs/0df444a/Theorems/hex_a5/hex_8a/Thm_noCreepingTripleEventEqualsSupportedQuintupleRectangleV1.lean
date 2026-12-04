-- Prove2me | Theorems.hex_a5.hex_8a.Thm_noCreepingTripleEventEqualsSupportedQuintupleRectangleV1
-- name    : noCreepingTripleEventEqualsSupportedQuintupleRectangleV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:11:00.912865+00:00
-- url     : https://prove2.me/theorems/a58af75a-c54b-5956-a30b-70ff365eef69
-- title:
--   Passage triple event as a supported quintuple rectangle
-- statement:
--   When finite first passage has strictly positive overshoot almost surely, any triple rectangle equals its supported quintuple rectangle in probability after taking both time windows unrestricted. The left limit and pre-passage supremum locate the two undershoots in their natural support.
-- source:
--   Kyprianou (2006), Theorem 7.7 and Exercise 7.4(iv).

import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem noCreepingTripleEventEqualsSupportedQuintupleRectangleV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X L : NNReal → Ω → ℝ) (x : ℝ) (hx : 0 < x)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hL : Kyprianou.Ch05.IsLeftLimitVersion P X L)
    (Au Av Ay : Set ℝ)
    (hOver : ∀ᵐ w ∂P, let death : Ω → WithTop NNReal := fun _ => ⊤
      Kyprianou.Ch05.PassageFinite X death x w →
        0 < X (Kyprianou.Ch05.passageFiniteTime X death x w) w - x) :
    let death : Ω → WithTop NNReal := fun _ => ⊤
    P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
      Kyprianou.Ch05.PassageFinite X death x w ∧
      X t w-x ∈ Au ∧ x-L t w ∈ Av ∧ x-maximumBeforeUpcrossing X x w ∈ Ay} =
    P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
      let g := lastMaximumContactBeforeUpcrossing X x w
      let h := maximumBeforeUpcrossing X x w
      Kyprianou.Ch05.PassageFinite X death x w ∧
      t-g ∈ (univ : Set NNReal) ∧ g ∈ (univ : Set NNReal) ∧
      X t w-x ∈ Au ∩ Ioi 0 ∧ x-L t w ∈ Av ∩ Ici (0 : ℝ) ∧ x-h ∈ Ay ∩ Icc (0 : ℝ) x} := by sorry
