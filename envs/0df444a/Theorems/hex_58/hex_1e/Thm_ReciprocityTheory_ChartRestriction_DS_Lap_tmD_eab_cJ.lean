-- Prove2me | Theorems.hex_58.hex_1e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmD_eab_cJ
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.tmD_eab_cJ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:26:06.541274+00:00
-- url     : https://prove2.me/theorems/581ed8e8-fe1f-5f3b-8fbd-90f47c5453c2
-- title:
--   Lap: tm D eab c J
-- statement:
--   The Lap construction uses the tm D eab c J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/TmDSingleMulVec.lean#L163-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/TmDSingleMulVec.lean#L163-L169

import Definitions.hex_92.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmAContDiffMulLeft
import Definitions.hex_2d.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmDSingleMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.tmD_eab_cJ (x₁ y : Fin (2 * r + k + 1) → ℂ) (a b : Fin (2 * r + k + 1)) {g : Mat k r}
    (hg : Formalism.REAL.inUJ ε g) : Formalism.REAL.Eab ε a b (cJ ε x₁ y) g = cJ ε x₁ (Matrix.single a b 1 *ᵥ y) g := by sorry
