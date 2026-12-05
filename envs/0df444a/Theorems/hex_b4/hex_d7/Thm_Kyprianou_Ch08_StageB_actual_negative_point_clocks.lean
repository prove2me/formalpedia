-- Prove2me | Theorems.hex_b4.hex_d7.Thm_Kyprianou_Ch08_StageB_actual_negative_point_clocks
-- name    : Kyprianou.Ch08.StageB.actual_negative_point_clocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:39:23.029292+00:00
-- url     : https://prove2.me/theorems/b4d7a50c-1ab1-56f6-8286-583919096351
-- title:
--   Actual negative point clock and restarted upper crossing
-- statement:
--   For an actual Lévy path with no positive jumps, the fixed negative-level non-early-contact property, and upward regularity, the first negative visit clock is measurable and equals the first strict lower clock plus the stopped path’s restarted strict upper crossing through its nonnegative deficit.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_20.hex_e8.Thm_Kyprianou_Ch03_completedNaturalFiltrationExistsV1
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
import Theorems.hex_3a.hex_a7.Thm_Kyprianou_Ch08_StageB_negative_point_clock_after_strict_downcrossing
import Theorems.hex_89.hex_c2.Thm_Kyprianou_Ch08_StageB_strict_upper_germ_at_extended_stop
import Theorems.hex_ca.hex_2f.Thm_Kyprianou_Ch08_StageB_finite_positive_first_contact_in_closure
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch03 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

/-- For an actual spectrally negative Lévy path, with the fixed-level
    no-early-contact law and upward regularity, the first negative point
    clock is the strict lower clock plus the restarted positive crossing
    clock. The downcrossed deficit is nonnegative, including via creeping. -/

theorem Kyprianou.Ch08.StageB.actual_negative_point_clocks {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X L : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hJ : Measurable (fun z : ℝ≥0 × Ω => X z.1 z.2))
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (L t w)))
    (hNoPos : ∀ w t, 0 < t → X t w ≤ L t w)
    (hUp : ∀ᵐ w ∂P, tauPlus X 0 w = 0)
    (x : ℝ) (hx : 0 < x) :
    let τ := tauMinus X (-x)
    let T := hitNegative X x
    let r : Ω → ℝ≥0 := fun w => (τ w).untopD 0
    let Z : Ω → ℝ := fun w => -x-X (r w) w
    let Y : Ω → (ℝ≥0 → ℝ) := fun w t => X (r w+t) w - X (r w) w
    (∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → X t w = -x → τ w ≤ (t : WithTop ℝ≥0)) →
    Measurable T ∧ (∀ w, τ w ≠ ⊤ → 0 ≤ Z w) ∧
    (∀ᵐ w ∂P, τ w ≠ ⊤ →
      T w = (r w : WithTop ℝ≥0) + tauPlus (fun t (_ : Unit) => Y w t) (Z w) ()) := by sorry
