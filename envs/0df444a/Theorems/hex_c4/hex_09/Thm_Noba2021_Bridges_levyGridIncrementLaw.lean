-- Prove2me | Theorems.hex_c4.hex_09.Thm_Noba2021_Bridges_levyGridIncrementLaw
-- name    : Noba2021.Bridges.levyGridIncrementLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:31:25.122231+00:00
-- url     : https://prove2.me/theorems/c409506c-4f7d-59a1-8ce8-c974507d9d29
-- title:
--   Ordered grid increment laws from Lévy marginals
-- statement:
--   Stationarity identifies each factor by the corresponding lag and independence assembles the finite product law.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levyGridIncrementLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hLaw : ∀ t, P.map (X t) = Q.map (Y t))
    (n : ℕ) (u : Fin (n+1) → ℝ≥0) (hu : Monotone u) :
    P.map (fun ω (i : Fin n) => X (u i.succ) ω-X (u i.castSucc) ω) =
      Q.map (fun ω (i : Fin n) => Y (u i.succ) ω-Y (u i.castSucc) ω) := by sorry
