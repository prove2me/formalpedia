-- Prove2me | Theorems.hex_b5.hex_f2.Thm_PositivityTheory_RgHe3_RootBounds_re_inner_real_smul
-- name    : PositivityTheory.RgHe3.RootBounds.re_inner_real_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:27:33.575167+00:00
-- url     : https://prove2.me/theorems/b5f25d60-4031-54fb-9564-aa58eb2cec28
-- title:
--   Root Bounds: re inner real smul
-- statement:
--   The Root Bounds construction uses the re inner real smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RootInnerBounds/RootBoundOfSquareIdentity.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RootInnerBounds/RootBoundOfSquareIdentity.lean#L19-L20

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

theorem PositivityTheory.RgHe3.RootBounds.re_inner_real_smul (r : ℝ) (v : M) : (⟪(r : ℂ) • v, v⟫_ℂ).re = r * ‖v‖ ^ 2 := by sorry
