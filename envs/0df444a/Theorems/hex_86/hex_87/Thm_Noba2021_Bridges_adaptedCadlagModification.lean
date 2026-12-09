-- Prove2me | Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
-- name    : Noba2021.Bridges.adaptedCadlagModification
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:14:59.327253+00:00
-- url     : https://prove2.me/theorems/868760ff-8f86-5a5d-bb45-f4932dd6d0a8
-- title:
--   An adapted everywhere càdlàg version
-- statement:
--   Modifying the actual process on a common null set gives an everywhere càdlàg version which remains adapted to its completed natural filtration.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter
open Noba2021
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.adaptedCadlagModification {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ Z : ℝ≥0 → Ω → ℝ, Adapted F Z ∧ Z 0 = (fun _ => 0) ∧
      (∀ ω, IsCadlag (fun t => Z t ω)) ∧ (∀ᵐ ω ∂P, ∀ t, Z t ω = M.X t ω) := by sorry
