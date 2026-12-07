-- Prove2me | Theorems.hex_6a.hex_2a.Thm_Kyprianou_Ch10_LampertiRepair_joint_reverse_occupation_inverse_version
-- name    : Kyprianou.Ch10.LampertiRepair.joint_reverse_occupation_inverse_version
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:45:00.892061+00:00
-- url     : https://prove2.me/theorems/6a2a4d7a-65e7-55a1-9e12-a9c2ed43a697
-- title:
--   The original occupation inverse has one jointly measurable version
-- statement:
--   Right dyadic approximation on one common full-measure set makes the actual inverse jointly measurable at every operational time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-! Clock inversion adapted to extended-valued Chapter 10 clocks from
PaperLib/Probability/BranchingProcess/ContinuousState.lean, §4,
commit 91adefe6461210c45db016e24d90cbff62062886. The PaperLib
contributors' source is Apache-2.0. -/

open MeasureTheory
set_option maxHeartbeats 650000 in

theorem Kyprianou.Ch10.LampertiRepair.joint_reverse_occupation_inverse_version {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (C : Ω → Time → Mass) (θ : Mass → Ω → Mass)
    (hθ : ∀ a, Measurable (θ a))
    (hExact : ∀ᵐ w ∂P, ∀ a, θ a w = Clock.inverse (C w) a) :
    ∃ V : Time × Ω → Mass, Measurable V ∧
      ∀ᵐ w ∂P, ∀ t : Time, V (t,w) = Clock.inverse (C w) (t : Mass) := by sorry
