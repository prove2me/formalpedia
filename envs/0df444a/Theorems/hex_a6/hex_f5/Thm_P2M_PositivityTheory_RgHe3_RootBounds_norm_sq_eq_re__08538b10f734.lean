-- Prove2me | Theorems.hex_a6.hex_f5.Thm_P2M_PositivityTheory_RgHe3_RootBounds_norm_sq_eq_re__08538b10f734
-- name    : P2M_PositivityTheory_RgHe3_RootBounds_norm_sq_eq_re__08538b10f734
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:27:25.178135+00:00
-- url     : https://prove2.me/theorems/a6f53044-a4e4-5606-b640-2c1f85de0b14
-- title:
--   P2 M Positivity Theory Rg He3 Root Bounds norm sq eq re  08538b10f734: P2 M Positivity Theory Rg He3 Root Bounds norm sq eq re  08538b10f734
-- statement:
--   The P2 M Positivity Theory Rg He3 Root Bounds norm sq eq re  08538b10f734 construction uses the P2 M Positivity Theory Rg He3 Root Bounds norm sq eq re  08538b10f734 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RootInnerBounds/RootBoundOfSquareIdentity.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RootInnerBounds/RootBoundOfSquareIdentity.lean#L15-L17

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_6b.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RootInnerBounds_RootBoundOfSquareIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.RootBounds
open ReciprocityTheory.ChartRestriction.DS
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem P2M_PositivityTheory_RgHe3_RootBounds_norm_sq_eq_re__08538b10f734 (x : M) : ‖x‖ ^ 2 = (⟪x, x⟫_ℂ).re := by sorry

alias «PositivityTheory».«RgHe3».«RootBounds».«norm_sq_eq_re'» := P2M_PositivityTheory_RgHe3_RootBounds_norm_sq_eq_re__08538b10f734
