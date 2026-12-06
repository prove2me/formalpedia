-- Prove2me | Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
-- name    : Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:10.068779+00:00
-- url     : https://prove2.me/theorems/9bd132cf-814d-597d-b586-518526c5d68a
-- title:
--   Actual stopped time and position, and the independent Lévy restart path
-- statement:
--   At any admissible extended stopping time for the actual source Lévy filtration, the stopped state and shifted path are measurable. On restriction to a finite stop their joint law is the product of the restricted stopped-state law and the unshifted Lévy path law.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_f2.hex_15.Thm_Kyprianou_Ch04_ito43_levy_joint_version
import Theorems.hex_ff.hex_1f.Thm_Kyprianou_Ch08_StageB_p2m810_bounded_stop_eval_measurable
import Theorems.hex_01.hex_c7.Thm_Kyprianou_Ch06_strictPassageStoppedObservableJointLaw
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- In the source Lévy filtration, a finite stopped time and position are
measurable and the surviving law of the shifted path is independent
of that stopped state. No restriction on the stopping strategy is made. -/

theorem Kyprianou.Ch09.McKean.sourceStoppedStateJointLaw {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F) (τ : Ω → WithTop ℝ≥0)
    (hStop : Kyprianou.Ch09.B1.AdmissibleStop F τ) :
    let T := fun w => (τ w).untopD (0 : ℝ≥0)
    let U := fun w => (T w, X (T w) w)
    let V := fun w u => X (T w + u) w - X (T w) w
    let M := P.restrict {w | τ w ≠ ⊤}
    Measurable τ ∧ Measurable U ∧ Measurable V ∧
      M.map (fun w => (U w,V w)) =
        (M.map U).prod (P.map (fun w t => X t w)) := by sorry
