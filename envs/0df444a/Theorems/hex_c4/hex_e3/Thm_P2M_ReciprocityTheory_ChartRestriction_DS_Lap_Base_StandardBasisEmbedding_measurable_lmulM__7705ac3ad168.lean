-- Prove2me | Theorems.hex_c4.hex_e3.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_measurable_lmulM__7705ac3ad168
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_measurable_lmulM__7705ac3ad168
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T14:33:12.933429+00:00
-- url     : https://prove2.me/theorems/c4e39d91-bcf7-59e5-bdf2-5c5a3048cb55
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Base Standard Basis Embedding measurable lmul M  7705ac3ad168: P2 M Reciprocity Theory Chart Restriction DS Lap Base Standard Basis Embedding measurabl
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Base Standard Basis Embedding measurable lmul M  7705ac3ad168 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Base Standard Basis Embedding measurable lmul M  7705ac3ad168 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/IsCompactUnitaryMat.lean#L155-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/IsCompactUnitaryMat.lean#L155-L160

import Definitions.hex_76.hex_d7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnitaryHaarColumns
import Definitions.hex_57.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_IsCompactUnitaryMat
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding
open Formalism.QuantumDeterminants
variable {k r : ℕ}
attribute [local instance] measUG
attribute [local instance] borelUG
attribute [local instance] compactUG

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_measurable_lmulM__7705ac3ad168 (s : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    Measurable (lmulM (k := k) (r := r) s) := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«Base».«StandardBasisEmbedding».«measurable_lmulM'» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_measurable_lmulM__7705ac3ad168
