-- Prove2me | Theorems.hex_92.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_key
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding.key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T14:33:15.509219+00:00
-- url     : https://prove2.me/theorems/92eb6122-97aa-5189-9afc-ccb5b2b2555f
-- title:
--   Standard Basis Embedding: key
-- statement:
--   The Standard Basis Embedding construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/IsCompactUnitaryMat.lean#L33-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/IsCompactUnitaryMat.lean#L33-L45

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.StandardBasisEmbedding.key {s : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hs : s ∈ UWset k r (z0 k r))
    {c : Fin (2 * r + k + 1)} (hc : ¬ bl k r c) (j : Fin (2 * r + k + 1)) :
    Hpk k r c j = ∑ b, Hpk k r c b * s b j := by sorry
