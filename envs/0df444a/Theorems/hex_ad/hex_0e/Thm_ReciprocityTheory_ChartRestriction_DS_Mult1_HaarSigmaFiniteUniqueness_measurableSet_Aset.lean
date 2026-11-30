-- Prove2me | Theorems.hex_ad.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_measurableSet_Aset
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness.measurableSet_Aset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:44:58.601997+00:00
-- url     : https://prove2.me/theorems/ad0e0b47-3c31-5081-96d6-1eea791f2435
-- title:
--   Haar Sigma Finite Uniqueness: measurable Set Aset
-- statement:
--   The Haar Sigma Finite Uniqueness construction uses the measurable Set Aset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JHaarSFA.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JHaarSFA.lean#L80-L81

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_fe.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSFA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
variable {U : Set (Mat k r)}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness.measurableSet_Aset (hU : IsClosedSubgroup U) : MeasurableSet (Aset U) := by sorry
