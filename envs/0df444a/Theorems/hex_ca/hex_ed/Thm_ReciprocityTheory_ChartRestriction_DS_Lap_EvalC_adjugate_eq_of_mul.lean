-- Prove2me | Theorems.hex_ca.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_adjugate_eq_of_mul
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.adjugate_eq_of_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T16:31:22.039791+00:00
-- url     : https://prove2.me/theorems/caed8d02-9478-501d-822b-28a5eb515a46
-- title:
--   Eval C: adjugate eq of mul
-- statement:
--   The Eval C construction uses the adjugate eq of mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/EvalMD.lean#L83-L88

import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.Capelli

theorem ReciprocityTheory.ChartRestriction.DS.Lap.EvalC.adjugate_eq_of_mul {n : ℕ} (g g' : Matrix (Fin n) (Fin n) ℂ) (h : g' * g = 1) :
    Matrix.adjugate g = g.det • g' := by sorry
