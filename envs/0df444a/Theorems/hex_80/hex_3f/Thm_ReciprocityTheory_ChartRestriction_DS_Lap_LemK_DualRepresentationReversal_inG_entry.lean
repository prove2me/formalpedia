-- Prove2me | Theorems.hex_80.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_DualRepresentationReversal_inG_entry
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal.inG_entry
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:29:16.133154+00:00
-- url     : https://prove2.me/theorems/803f9f73-c763-5c45-b9b6-0d83e57f7aa1
-- title:
--   Dual Representation Reversal: in G entry
-- statement:
--   The Dual Representation Reversal construction uses the in G entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/OfDInjective.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/OfDInjective.lean#L102-L108

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_6d.hex_c3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoA
import Definitions.hex_9e.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_OfDInjective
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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.DualRepresentationReversal.inG_entry {ε : Fin n → Bool} {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (a b : Fin n) :
    X b a = (if ε a = ε b then -1 else 1) * conj (X a b) := by sorry
