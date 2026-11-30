-- Prove2me | Theorems.hex_4f.hex_6e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_mat_eq_of_mulVec__e8e3eba1e73b
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_mat_eq_of_mulVec__e8e3eba1e73b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:41:04.425296+00:00
-- url     : https://prove2.me/theorems/4f6e4ebe-0d78-57bc-85e1-0571a49c028c
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Mult1 Inv Chr mat eq of mul Vec  e8e3eba1e73b: P2 M Reciprocity Theory Chart Restriction DS Mult1 Inv Chr mat eq of mul Vec  e8e3eba1e73b
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Mult1 Inv Chr mat eq of mul Vec  e8e3eba1e73b construction uses the P2 M Reciprocity Theory Chart Restriction DS Mult1 Inv Chr mat eq of mul Vec  e8e3eba1e73b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCharA.lean#L73-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvCharA.lean#L73-L78

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_b1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCharA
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
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvChr
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r : ℕ)

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_mat_eq_of_mulVec__e8e3eba1e73b {A B : Mat k r} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Mult1».«InvChr».«mat_eq_of_mulVec'» := P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_InvChr_mat_eq_of_mulVec__e8e3eba1e73b
