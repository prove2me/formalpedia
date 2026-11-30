-- Prove2me | Theorems.hex_89.hex_8c.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_bw_off__055ea49a401b
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_bw_off__055ea49a401b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:32:19.417183+00:00
-- url     : https://prove2.me/theorems/898c73e6-e301-5eac-a414-aa1675a32aa3
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Base Standard Basis Embedding bw off  055ea49a401b: P2 M Reciprocity Theory Chart Restriction DS Lap Base Standard Basis Embedding bw off  055ea49a401b
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Base Standard Basis Embedding bw off  055ea49a401b construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Base Standard Basis Embedding bw off  055ea49a401b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/UnitaryHaarColumns.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/UnitaryHaarColumns.lean#L91-L95

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_76.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnitaryHaarColumns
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
open Formalism.QuantumDeterminants
variable {k r : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_bw_off__055ea49a401b (h : Matrix (Fin k) (Fin k) ℂ) {i j : Fin (2 * r + k + 1)}
    (hi : bl k r i) (hj : ¬ bl k r j) : Formalism.MainNotions.S.blockW k r h i j = 0 := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«Base».«StandardBasisEmbedding».«bw_off'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_bw_off__055ea49a401b
