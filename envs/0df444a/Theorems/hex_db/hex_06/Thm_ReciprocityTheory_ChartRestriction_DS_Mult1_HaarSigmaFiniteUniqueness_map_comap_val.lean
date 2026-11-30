-- Prove2me | Theorems.hex_db.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_map_comap_val
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness.map_comap_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:24:27.574409+00:00
-- url     : https://prove2.me/theorems/db06d9fe-563b-5c29-8de2-901fea062f63
-- title:
--   Haar Sigma Finite Uniqueness: map comap val
-- statement:
--   The Haar Sigma Finite Uniqueness construction uses the map comap val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JHaarSFA.lean#L136-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JHaarSFA.lean#L136-L140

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
variable {k r : ℕ} {U : Set (Mat k r)} [hU : Fact (IsClosedSubgroup U)]

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness.map_comap_val (μ : Measure (Mt k r)) (hc : μ (Aset U)ᶜ = 0) :
    (μ.comap (Subtype.val : Aset U → Mt k r)).map Subtype.val = μ := by sorry
