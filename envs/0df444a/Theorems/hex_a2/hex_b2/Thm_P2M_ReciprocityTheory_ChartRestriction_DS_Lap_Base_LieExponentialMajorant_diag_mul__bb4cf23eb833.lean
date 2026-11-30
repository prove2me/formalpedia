-- Prove2me | Theorems.hex_a2.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_diag_mul__bb4cf23eb833
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_diag_mul__bb4cf23eb833
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:34:19.576631+00:00
-- url     : https://prove2.me/theorems/a2b258ac-b87c-5ed7-9d68-819ff06256dd
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Base Lie Exponential Majorant diag mul  bb4cf23eb833: P2 M Reciprocity Theory Chart Restriction DS Lap Base Lie Exponential Majorant diag mul  bb4cf23e
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Base Lie Exponential Majorant diag mul  bb4cf23eb833 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Base Lie Exponential Majorant diag mul  bb4cf23eb833 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/LieExponentialMajorantHolds.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/LieExponentialMajorantHolds.lean#L15-L18

import Definitions.hex_24.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqZeroOfInPOfNoncompactRankZero
import Definitions.hex_d1.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_LieExponentialMajorantHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
variable {n : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_diag_mul__bb4cf23eb833 (a b : Fin n → ℝ) :
    diagonal (fun i => (a i : ℂ)) * diagonal (fun i => (b i : ℂ)) =
      diagonal (fun i => ((a i * b i : ℝ) : ℂ)) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«Base».«LieExponentialMajorant».«diag_mul'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_diag_mul__bb4cf23eb833
