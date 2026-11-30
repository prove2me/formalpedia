-- Prove2me | Theorems.hex_7c.hex_5a.Thm_Kyprianou_Ch05_levyIrregularTailClocksV1
-- name    : Kyprianou.Ch05.levyIrregularTailClocksV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:36:01.538051+00:00
-- url     : https://prove2.me/theorems/7c5a2804-cf59-524a-a286-170baaa94824
-- title:
--   Irregular countable tail hitting clocks increase to a zero-valued return
-- statement:
--   The countable tail clocks are increasing stopping times and each finite tail clock attains a tail level almost surely. Quasi-left-continuity at their finite limit and convergence of the levels imply return to zero; nonzero attained levels enforce strict inequality.
-- source:
--   Bretagnolle (1971), Lemma 4; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyIrregularTailClocksV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ) (hy : ∀ n, y n ≠ 0) (hy0 : Tendsto y atTop (nhds 0))
    (hirreg : P {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} = 0) :
    let Tn := fun n w => ⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y (n+j)} w
    let T := fun w => ⨆ n : ℕ, Tn n w
    (∀ n, IsStoppingTime F (Tn n)) ∧ IsStoppingTime F T ∧
    (∀ w, Monotone (fun n => Tn n w)) ∧
    (∀ᵐ w ∂P, (∀ n, Tn n w ≠ ⊤ →
      ∃ j, n ≤ j ∧ X ((Tn n w).untopD 0) w = y j) ∧
      (T w ≠ ⊤ → 0 < T w ∧ X ((T w).untopD 0) w = 0 ∧
        ∀ n, Tn n w < T w)) := by sorry
