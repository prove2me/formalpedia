-- Prove2me | Theorems.hex_b1.hex_5f.Thm_PositivityTheory_RgHe3_trial_of_inputs
-- name    : PositivityTheory.RgHe3.trial_of_inputs
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T22:21:58.049758+00:00
-- url     : https://prove2.me/theorems/b15f545a-7d52-5d15-b6cf-52efc58a9d68
-- title:
--   Rg He3: trial of inputs
-- statement:
--   The Rg He3 construction uses the trial of inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/NormDifferenceBounds/TrialOfInputs.lean#L50-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/NormDifferenceBounds/TrialOfInputs.lean#L50-L166

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_c5.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_NormDifferenceBounds_TrialOfInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open trialData

theorem PositivityTheory.RgHe3.trial_of_inputs : DSData → Mom2 → Approx → Restrict → Trial := by sorry
