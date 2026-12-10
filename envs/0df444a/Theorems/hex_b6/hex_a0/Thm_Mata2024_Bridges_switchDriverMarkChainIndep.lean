-- Prove2me | Theorems.hex_b6.hex_a0.Thm_Mata2024_Bridges_switchDriverMarkChainIndep
-- name    : Mata2024.Bridges.switchDriverMarkChainIndep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:29:31.832392+00:00
-- url     : https://prove2.me/theorems/b6a03628-cba4-5c51-a3d4-2fa91f25d82e
-- title:
--   Each driver and transition mark is independent of the chain
-- statement:
--   Project the full driver and mark family from the given product independence with the complete chain history.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.switchDriverMarkChainIndep {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j k : E) (n : ℕ) :
    let H := fun ω => (fun l => S.state l ω, fun l => S.hold l ω)
    Measurable H ∧ IndepFun (S.driver (n,j)) H (S.Pmap i) ∧
      IndepFun (S.mark (n,j,k)) H (S.Pmap i) := by sorry
