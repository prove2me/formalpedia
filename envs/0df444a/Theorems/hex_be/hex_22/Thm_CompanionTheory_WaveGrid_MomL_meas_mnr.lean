-- Prove2me | Theorems.hex_be.hex_22.Thm_CompanionTheory_WaveGrid_MomL_meas_mnr
-- name    : CompanionTheory.WaveGrid.MomL.meas_mnr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:56.71263+00:00
-- url     : https://prove2.me/theorems/be22a31d-8e55-52a1-bcca-c74cebd5628c
-- title:
--   Mom L: meas mnr
-- statement:
--   The Mom L construction uses the meas mnr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/ProductMoment.lean#L419-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/ProductMoment.lean#L419-L428

import Definitions.hex_29.hex_5a.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_BigCellDerivativeExpansionOfIsDSOfCoefOf
import Mathlib
import Definitions.hex_8a.hex_2c.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_ProductMoment
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset CompanionTheory.WaveGrid.Ball
open scoped InnerProductSpace ENNReal
noncomputable section
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.MomL

theorem CompanionTheory.WaveGrid.MomL.meas_mnr {r j : ℕ} (hj : j ≤ r) : Measurable fun c : Fin (r + 1) → ℂ => mnr hj (TBB.bigPt r c) := by sorry
