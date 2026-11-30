-- Prove2me | Theorems.hex_d9.hex_47.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_compact_unitary_of_hypotheses
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.compact_unitary_of_hypotheses
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T09:50:24.07369+00:00
-- url     : https://prove2.me/theorems/d947e30b-af35-4bf1-81f9-dc0c612b63a0
-- title:
--   A: compact unitary of hypotheses
-- statement:
--   The A construction uses the compact unitary of hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/SharpIntegralGNOfStructuralFacts.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/SharpIntegralGNOfStructuralFacts.lean#L16-L17

import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_cb.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_SharpIntegralGNOfStructuralFacts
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
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.compact_unitary_of_hypotheses (h : UnitaryGroupStructuralFacts) : CompactW := by sorry
