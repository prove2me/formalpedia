-- Prove2me | Theorems.hex_66.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvGrp_col_apply
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.col_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:29:44.739847+00:00
-- url     : https://prove2.me/theorems/66ec2f1b-bf1c-4923-8b28-02af8e2bbe12
-- title:
--   Inv Grp: col apply
-- statement:
--   The Inv Grp construction uses the col apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JInvGroupA.lean#L69-L70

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
variable (γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.InvGrp.col_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : (M *ᵥ bvec j) i = M i j := by sorry
