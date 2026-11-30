-- Prove2me | Theorems.hex_be.hex_1d.Thm_PositivityTheory_RgHe3_FarParameters_large_parameter_sqrt_bound
-- name    : PositivityTheory.RgHe3.FarParameters.large_parameter_sqrt_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:34:34.222152+00:00
-- url     : https://prove2.me/theorems/be1d6492-e31c-5e2d-9e3e-9c14ef585ed1
-- title:
--   Far Parameters: large parameter sqrt bound
-- statement:
--   The Far Parameters construction uses the large parameter sqrt bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/FarWeightBounds/LargeParameterSqrtBound.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/FarWeightBounds/LargeParameterSqrtBound.lean#L14-L26

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_32.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_FarWeightBounds_LargeParameterSqrtBound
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
open PositivityTheory.RgHe3.FarParameters

theorem PositivityTheory.RgHe3.FarParameters.large_parameter_sqrt_bound {A B t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ht : (A + B + 1) ^ 2 ≤ t) :
    A + B * Real.sqrt t < t ∧ 1 ≤ Real.sqrt t := by sorry
