-- Prove2me | Theorems.hex_61.hex_2a.Thm_Kyprianou_Ch06_Bridges_preterminalExcursionDenseEnumerationV2
-- name    : Kyprianou.Ch06.Bridges.preterminalExcursionDenseEnumerationV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:54:39.237307+00:00
-- url     : https://prove2.me/theorems/612afe28-0b34-5582-9598-1e4246c6de1f
-- title:
--   Dense-time enumeration of the preterminal excursion counting measure
-- statement:
--   Every nonempty inverse-clock jump contains a point of a countable dense time sequence, where the clock equals its excursion label. Use the least index of that label to enumerate each preterminal marked point exactly once, then reindex the sum of Dirac measures.
-- source:
--   Kyprianou (2006), Theorem 6.15

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Measure.GiryMonad
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The preterminal counting measure can be enumerated by the first occurrence
of each eligible local-time label on a countable dense time sequence. -/
theorem Kyprianou.Ch06.Bridges.preterminalExcursionDenseEnumerationV2 {Omega : Type} (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal) (w : Omega)
    (q : Nat → NNReal) (hq : Dense (range q))
    (hm : Monotone (fun t => L t w)) :
    preterminalExcursionConfigurationV2 X L w =
      Measure.sum (fun n : Nat =>
        let s := L (q n) w
        if 0 < s ∧ (s : WithTop NNReal) < totalLocalTimeV2 L w ∧
            (∀ j : Nat, j < n → L (q j) w ≠ s) then
          match indexedExcursionV2 X L s w with
          | some m => Measure.dirac (s,m)
          | none => 0
        else 0) := by
  sorry
