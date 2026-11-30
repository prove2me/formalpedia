-- Prove2me | Theorems.hex_ba.hex_02.Thm_PositivityTheory_RgHe3_BaseIntegrality_two_mul_int
-- name    : PositivityTheory.RgHe3.BaseIntegrality.two_mul_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T16:49:43.265941+00:00
-- url     : https://prove2.me/theorems/ba027a65-1dde-56f0-b820-e61962a07238
-- title:
--   Base Integrality: two mul int
-- statement:
--   The Base Integrality construction uses the two mul int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IntegerLowerBounds/BaseOfFarModelsFrame.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IntegerLowerBounds/BaseOfFarModelsFrame.lean#L14-L17

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f3.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IntegerLowerBounds_BaseOfFarModelsFrame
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
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open PositivityTheory.RgHe3.BaseIntegrality

theorem PositivityTheory.RgHe3.BaseIntegrality.two_mul_int {m : ℕ} {lam : Fin m → ℝ} (h : Formalism.QuantumDeterminants.IsHCParam lam) (a : Fin m) :
    ∃ z : ℤ, 2 * lam a = z := by sorry
