-- Prove2me | Theorems.hex_a2.hex_b0.Thm_Kyprianou_Ch07_Bridges_commonPathPassageObservables
-- name    : Kyprianou.Ch07.Bridges.commonPathPassageObservables
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:04:26.785392+00:00
-- url     : https://prove2.me/theorems/a2b0abc5-fcd0-55bb-b463-0f1e03e520da
-- title:
--   Common path equality preserves all pre-passage observables
-- statement:
--   On the common full-measure set, equality at every time gives identical strict crossing sets, hence crossing time, overshoot, pre-passage supremum, running maxima and last maximum contact. This is a pathwise transfer, not merely equality of finite-dimensional distributions.
-- source:
--   Kyprianou (2006), Chapters 3, 5, 6 and 7; shared reuse adapter.

import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.commonPathPassageObservables {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X Y : NNReal → Omega → Real)
    (hEq : ∀ᵐ w ∂P, ∀ t, Y t w = X t w) :
    ∀ᵐ w ∂P, ∀ x : Real,
      let death : Omega → WithTop NNReal := fun _ => ⊤
      (Kyprianou.Ch05.PassageFinite Y death x w ↔
        Kyprianou.Ch05.PassageFinite X death x w) ∧
      Kyprianou.Ch05.passageFiniteTime Y death x w =
        Kyprianou.Ch05.passageFiniteTime X death x w ∧
      Kyprianou.Ch05.passageOvershoot Y death x w =
        Kyprianou.Ch05.passageOvershoot X death x w ∧
      Kyprianou.Ch07.maximumBeforeUpcrossing Y x w =
        Kyprianou.Ch07.maximumBeforeUpcrossing X x w ∧
      Kyprianou.Ch07.lastMaximumContactBeforeUpcrossing Y x w =
        Kyprianou.Ch07.lastMaximumContactBeforeUpcrossing X x w ∧
      (∀ t : NNReal, Kyprianou.Ch06.runningMaximum Y t w =
        Kyprianou.Ch06.runningMaximum X t w) := by
  sorry
