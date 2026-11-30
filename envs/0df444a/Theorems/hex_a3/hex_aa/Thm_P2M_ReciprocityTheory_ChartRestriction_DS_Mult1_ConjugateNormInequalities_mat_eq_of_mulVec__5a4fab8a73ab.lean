-- Prove2me | Theorems.hex_a3.hex_aa.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_mat_eq_of_mulVec__5a4fab8a73ab
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_mat_eq_of_mulVec__5a4fab8a73ab
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:41:03.337032+00:00
-- url     : https://prove2.me/theorems/a3aaa102-4888-5212-bf4b-194fa5ec6f06
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Mult1 Conjugate Norm Inequalities mat eq of mul Vec  5a4fab8a73ab: P2 M Reciprocity Theory Chart Restriction DS Mult1 Conjugate Norm Inequalities mat eq of
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Mult1 Conjugate Norm Inequalities mat eq of mul Vec  5a4fab8a73ab construction uses the P2 M Reciprocity Theory Chart Restriction DS Mult1 Conjugate Norm Inequalities mat eq of mul Vec  5a4fab8a73ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JPairsA.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JPairsA.lean#L78-L80

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairsA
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
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r : ℕ)

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_mat_eq_of_mulVec__5a4fab8a73ab {A B : Mat k r} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Mult1».«ConjugateNormInequalities».«mat_eq_of_mulVec'» := P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_mat_eq_of_mulVec__5a4fab8a73ab
