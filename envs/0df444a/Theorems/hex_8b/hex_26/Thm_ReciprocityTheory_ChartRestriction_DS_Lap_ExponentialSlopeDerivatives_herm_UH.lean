-- Prove2me | Theorems.hex_8b.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_herm_UH
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives.herm_UH
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:23:50.440639+00:00
-- url     : https://prove2.me/theorems/8b26fc07-a7c8-50db-970c-77a11b5906b3
-- title:
--   Exponential Slope Derivatives: herm UH
-- statement:
--   The Exponential Slope Derivatives construction uses the herm UH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/HasDerivAtExp.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/HasDerivAtExp.lean#L92-L94

import Definitions.hex_5c.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_StepDownStatement
import Definitions.hex_be.hex_f7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_HasDerivAtExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.ExponentialSlopeDerivatives.herm_UH {n : ℕ} {H s : Matrix (Fin n) (Fin n) ℂ} (hs : sᴴ * H * s = H) (a b : Fin n → ℂ) :
    star (s *ᵥ a) ⬝ᵥ (H *ᵥ (s *ᵥ b)) = star a ⬝ᵥ (H *ᵥ b) := by sorry
