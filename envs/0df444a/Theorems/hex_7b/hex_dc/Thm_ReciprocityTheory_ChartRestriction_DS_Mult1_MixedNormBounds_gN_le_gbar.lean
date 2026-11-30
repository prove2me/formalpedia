-- Prove2me | Theorems.hex_7b.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MixedNormBounds_gN_le_gbar
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds.gN_le_gbar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:45:35.336594+00:00
-- url     : https://prove2.me/theorems/7bdcce30-e085-5bd4-9327-74f835c8be1d
-- title:
--   Mixed Norm Bounds: g N le gbar
-- statement:
--   The Mixed Norm Bounds construction uses the g N le gbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JMixedA.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JMixedA.lean#L20-L36

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairsA
import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
import Definitions.hex_b6.hex_b9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JMixedA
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ConjugateNormInequalities
variable {k r : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds.gN_le_gbar {γ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ} (hE : IsUnit (embWb k r γ).det) (y : Mat k r) :
    gN y ≤ (gN (embWb k r γ) * gN (embWb k r γ)⁻¹) ^ 2 * gN (gbar k r γ y) := by sorry
