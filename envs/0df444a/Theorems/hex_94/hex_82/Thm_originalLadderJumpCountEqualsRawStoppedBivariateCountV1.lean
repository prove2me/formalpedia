-- Prove2me | Theorems.hex_94.hex_82.Thm_originalLadderJumpCountEqualsRawStoppedBivariateCountV1
-- name    : originalLadderJumpCountEqualsRawStoppedBivariateCountV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:40:01.16273+00:00
-- url     : https://prove2.me/theorems/9482439a-07b5-534e-ae9a-373a02e91236
-- title:
--   Actual ladder jumps agree pointwise with the raw stopped bivariate jump count
-- statement:
--   For the inverse maximum clock and its running-maximum height process, the count of finite jumps in any selected time-increment and real height-increment sets over a fixed positive-label horizon equals the count computed from the raw stopped pair. The original inverse left-time and real left-height supremum are preserved.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem originalLadderJumpCountEqualsRawStoppedBivariateCountV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (hM : ∀ t : NNReal, 0 ≤ runningMaximum X t w)
    (hMono : Monotone (fun t => runningMaximum X t w))
    (h : NNReal) (At : Set NNReal) (Ah : Set ℝ) :
    let τ (s : NNReal) := inverseLocalTime L s w
    let D := sSup ((fun t : NNReal => (L t w:WithTop NNReal)) '' univ)
    let p (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D then
        (τ s,(runningMaximum X ((τ s).untopD 0) w).toNNReal) else (⊤,⊤)
    let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
    let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
    (∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
        (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
        ((p s).2.untopD 0 - (yl s).untopD 0:NNReal) ∈
          (fun u : NNReal => (u:ℝ)) ⁻¹' Ah then (1:ENNReal) else 0) =
      ∑' s : NNReal, if 0 < s ∧ s ≤ h then
        if τ s ≠ ⊤ ∧ inverseLocalTimeLeft L s w ≠ ⊤ ∧
          ( (τ s).untopD 0 - (inverseLocalTimeLeft L s w).untopD 0 ∈ At ∧
            runningMaximum X ((τ s).untopD 0) w -
              sSup {a : ℝ | ∃ r : NNReal, r < s ∧ τ r ≠ ⊤ ∧
                a = runningMaximum X ((τ r).untopD 0) w} ∈ Ah) then (1:ENNReal) else 0
      else 0 := by
  sorry
