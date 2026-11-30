-- Prove2me | Theorems.hex_a3.hex_55.Thm_PositivityTheory_RgHe3_root_bound_of_square_identity
-- name    : PositivityTheory.RgHe3.root_bound_of_square_identity
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:29:43.242131+00:00
-- url     : https://prove2.me/theorems/a3552060-3b93-56ec-ab79-ea92484a030c
-- title:
--   Rg He3: root bound of square identity
-- statement:
--   The Rg He3 construction uses the root bound of square identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RootInnerBounds/RootBoundOfSquareIdentity.lean#L31-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RootInnerBounds/RootBoundOfSquareIdentity.lean#L31-L69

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
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS RootBounds

theorem PositivityTheory.RgHe3.root_bound_of_square_identity : SqId → RootBd := by sorry
