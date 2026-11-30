-- Prove2me | Theorems.hex_6c.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_mem_cjV
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal.mem_cjV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:55:35.083166+00:00
-- url     : https://prove2.me/theorems/6c0d6136-d1bc-40ee-b397-e973e918cf31
-- title:
--   Dual Representation Reversal: mem cj V
-- statement:
--   The Dual Representation Reversal construction uses the mem cj V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/WeightVectorTensorEqDual.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/WeightVectorTensorEqDual.lean#L74-L77

import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RealSmulCj
import Definitions.hex_53.hex_64.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_WeightVectorTensorEqDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix ComplexConjugate
open ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal.mem_cjV {V : Submodule ℂ D} (x : cjSub D) : x ∈ cjV V ↔ toD x ∈ V := by sorry
