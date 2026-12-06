-- Prove2me | Theorems.hex_8e.hex_3b.Thm_CompanionTheory_WaveGrid_MomL_fixes_wedge
-- name    : CompanionTheory.WaveGrid.MomL.fixes_wedge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:52:49.799088+00:00
-- url     : https://prove2.me/theorems/8e3bf976-2da2-57ed-8ad3-e05ed471a98b
-- title:
--   Mom L: fixes wedge
-- statement:
--   The Mom L construction uses the fixes wedge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/ProductMoment.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/BesselWaveGrids/ProductMoment.lean#L21-L42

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

theorem CompanionTheory.WaveGrid.MomL.fixes_wedge (hj : j ≤ r) {z : Fin (2 * r + k + 1) → ℂ} (hz : Formalism.QuantumDeterminants.inWb k r z) :
    ∀ s ∈ Formalism.QuantumDeterminants.Sset k r z, cmp (j + 1) s *ᵥ wedge (fvL hj z) = wedge (fvL hj z) := by sorry
