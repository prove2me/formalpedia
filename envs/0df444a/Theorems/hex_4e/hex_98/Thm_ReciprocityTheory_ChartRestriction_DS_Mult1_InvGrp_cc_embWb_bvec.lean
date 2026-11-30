-- Prove2me | Theorems.hex_4e.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_cc_embWb_bvec
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.cc_embWb_bvec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:03:54.402999+00:00
-- url     : https://prove2.me/theorems/4e989b29-e84e-4c8f-aff1-1b41039133f4
-- title:
--   Inv Grp: cc emb Wb bvec
-- statement:
--   The Inv Grp construction uses the cc emb Wb bvec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L237-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L237-L241

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp
variable {k r : ℕ}
variable {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
variable (hG : IsClosedSubgroup (GV k r)) (hEG : embWb k r γ ∈ GV k r)
include hG hEG

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.cc_embWb_bvec (j : Fin (k + 1)) :
    cc γ (embWb k r γ *ᵥ bvec (wI k r j)) = embWb k r γ *ᵥ bvec (wI k r j) := by sorry
