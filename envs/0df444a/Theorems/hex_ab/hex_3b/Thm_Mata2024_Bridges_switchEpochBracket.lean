-- Prove2me | Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
-- name    : Mata2024.Bridges.switchEpochBracket
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T15:50:53.637497+00:00
-- url     : https://prove2.me/theorems/ab3bcf46-d302-5a62-b29c-8aeee2272cc2
-- title:
--   Bounds for the active regime index
-- statement:
--   The epochs strictly increase, the active index is the unique bracket, and the concatenated driver starts at zero in the specified initial state.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchEpochBracket {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    ∀ᵐ ω ∂S.Pmap i,
      StrictMono (fun n => epoch S n ω) ∧ segmentIndex S 0 ω = 0 ∧ S.H 0 ω = i ∧ S.X 0 ω = 0 ∧
        ∀ t n, segmentIndex S t ω = n ↔ epoch S n ω ≤ t ∧ t < epoch S (n+1) ω := by sorry
