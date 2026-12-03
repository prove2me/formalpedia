-- Prove2me | Theorems.hex_49.hex_2b.Thm_PositivityTheory_RgHe3_trialData_term_le
-- name    : PositivityTheory.RgHe3.trialData.term_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T22:21:56.180156+00:00
-- url     : https://prove2.me/theorems/492b6dd2-0460-5c81-bd90-b4210fbaa705
-- title:
--   trial Data: term le
-- statement:
--   The trial Data construction uses the term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/NormDifferenceBounds/TrialOfInputs.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/NormDifferenceBounds/TrialOfInputs.lean#L32-L45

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
open PositivityTheory.RgHe3.trialData

theorem PositivityTheory.RgHe3.trialData.term_le {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (I : V →ₗ[ℂ] W) (hI : ∀ z, ‖I z‖ = ‖z‖) (P : V →ₗ[ℂ] V) (Q : W →ₗ[ℂ] W)
    (hPQ : ∀ z, I (P z) = Q (I z)) (c : ℂ) (η w : V) :
    ‖Q (I (η - w)) - c • I (η - w)‖ ^ 2 ≤ 2 * ‖P η - c • η‖ ^ 2 + 4 * ‖P w‖ ^ 2 + 4 * (‖c‖ ^ 2 * ‖w‖ ^ 2) := by sorry
