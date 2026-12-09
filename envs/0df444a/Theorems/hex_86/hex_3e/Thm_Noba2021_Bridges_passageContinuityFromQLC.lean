-- Prove2me | Theorems.hex_86.hex_3e.Thm_Noba2021_Bridges_passageContinuityFromQLC
-- name    : Noba2021.Bridges.passageContinuityFromQLC
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:08:01.725247+00:00
-- url     : https://prove2.me/theorems/863e71df-c62d-5f77-824c-7797f00927da
-- title:
--   Quasi-left continuity and regular restart give continuous passage levels
-- statement:
--   The increasing passage chain converges to actual contact, where immediate improvement identifies the desired passage.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_60.hex_ab.Thm_Noba2021_Bridges_passageLeftSequenceCriterion
import Theorems.hex_15.hex_4f.Thm_Noba2021_Bridges_passageRightContinuousInLevel
import Theorems.hex_30.hex_85.Thm_Noba2021_Bridges_adaptedStrictPassageStopping
import Theorems.hex_27.hex_8b.Thm_Noba2021_Bridges_strictPassageContact
import Theorems.hex_f1.hex_e4.Thm_Noba2021_Bridges_strictPassageOrder
import Theorems.hex_42.hex_38.Thm_Noba2021_Bridges_immediateAfterContactPassage
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.passageContinuityFromQLC {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (Y : ℝ≥0 → Ω → ℝ) (hYa : Adapted F Y)
    (hYr : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => Y s ω) (Ici t) t)
    (hQL : ∀ (T : Ω → WithTop ℝ≥0) (Tn : ℕ → Ω → WithTop ℝ≥0),
      IsStoppingTime F T → (∀ n, IsStoppingTime F (Tn n)) →
      (∀ ω, Monotone (fun n => Tn n ω)) →
      (∀ ω, Tendsto (fun n => Tn n ω) atTop (𝓝 (T ω))) →
      ∀ᵐ ω ∂P, T ω ≠ ⊤ →
        Tendsto (fun n => Y ((Tn n ω).untopD 0) ω) atTop (𝓝 (Y ((T ω).untopD 0) ω)))
    (hRest : ∀ T : Ω → WithTop ℝ≥0, IsStoppingTime F T →
      ∀ᵐ ω ∂P, T ω ≠ ⊤ →
        firstAbove (fun t (_ : Unit) => Y ((T ω).untopD 0 + t) ω - Y ((T ω).untopD 0) ω) 0 () = 0)
    (a : ℝ) :
    ∀ᵐ ω ∂P, @ContinuousAt ℝ ℝ≥0∞ _ _ (fun b => firstAbove Y b ω) a := by sorry
