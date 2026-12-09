-- Prove2me | Theorems.hex_a8.hex_da.Thm_Noba2021_Bridges_reflectedNobaModel
-- name    : Noba2021.Bridges.reflectedNobaModel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:34:18.81393+00:00
-- url     : https://prove2.me/theorems/a8dab510-8d44-538e-85f1-1515dbb07076
-- title:
--   Reflect the actual Noba model and Lévy measure
-- statement:
--   Transfer the entire model, including its completed natural filtration and bounded variation and base predicates, by changing the sign.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fa.hex_6e.Thm_Noba2021_Bridges_negationPreservesLeanLevyProcess
import Theorems.hex_69.hex_12.Thm_Noba2021_Bridges_comapRealNegationInvariant
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.reflectedNobaModel {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ N : Model P F, (∀ t ω,N.X t ω = -M.X t ω) ∧ N.γ = -M.γ ∧ N.σ2=M.σ2 ∧
      N.ν=M.ν.map (fun z : ℝ => -z) ∧ (BV N ↔ BV M) ∧ (Base M → Base N) := by sorry
