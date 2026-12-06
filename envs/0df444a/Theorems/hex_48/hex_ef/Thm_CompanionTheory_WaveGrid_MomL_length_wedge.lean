-- Prove2me | Theorems.hex_48.hex_ef.Thm_CompanionTheory_WaveGrid_MomL_length_wedge
-- name    : CompanionTheory.WaveGrid.MomL.length_wedge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:50:25.894169+00:00
-- url     : https://prove2.me/theorems/48ef82e0-4be8-5e83-8827-a7597de6ad25
-- title:
--   Mom L: length wedge
-- statement:
--   The Mom L construction uses the length wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/ProductMoment.lean#L52-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/ProductMoment.lean#L52-L69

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
variable {k r j : ℕ}

theorem CompanionTheory.WaveGrid.MomL.length_wedge (hj : j ≤ r) (z : Fin (2 * r + k + 1) → ℂ) (g : Mx k r) :
    ∑ J, ‖(cmp (j + 1) g⁻¹ *ᵥ wedge (fvL hj z)) J‖ ^ 2 =
      ∏ a : Fin (j + 1), lenA k r z g (Fin.castLE (by omega) a) ^ 2 := by sorry
