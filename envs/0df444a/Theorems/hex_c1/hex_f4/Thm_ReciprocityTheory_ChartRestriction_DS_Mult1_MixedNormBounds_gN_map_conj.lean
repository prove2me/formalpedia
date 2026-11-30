-- Prove2me | Theorems.hex_c1.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_MixedNormBounds_gN_map_conj
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds.gN_map_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:45:36.212416+00:00
-- url     : https://prove2.me/theorems/c1f4a802-a69a-533f-abba-9a8dbc3d2f0e
-- title:
--   Mixed Norm Bounds: g N map conj
-- statement:
--   The Mixed Norm Bounds construction uses the g N map conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JMixedA.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JMixedA.lean#L17-L18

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.MixedNormBounds.gN_map_conj (M : Mat k r) : gN (M.map (starRingEnd ℂ)) = gN M := by sorry
