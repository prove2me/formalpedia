-- Prove2me | Theorems.hex_94.hex_0b.Thm_PositivityTheory_RgHe3_DropRoots_dot_root
-- name    : PositivityTheory.RgHe3.DropRoots.dot_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:28.672606+00:00
-- url     : https://prove2.me/theorems/940b7a34-28df-5e40-badb-642bc13a01b2
-- title:
--   Drop Roots: dot root
-- statement:
--   The Drop Roots construction uses the dot root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RhoAbsoluteBounds/AbsRhoCLe.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RhoAbsoluteBounds/AbsRhoCLe.lean#L23-L24

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_27.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_KhwLowKSubRootEqZero
import Definitions.hex_06.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RhoAbsoluteBounds_AbsRhoCLe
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
open PositivityTheory PositivityTheory.RgHe3 PositivityTheory.RgHe3.DropRoots
open ReciprocityTheory.ChartRestriction.DS

theorem PositivityTheory.RgHe3.DropRoots.dot_root {n : ℕ} (x : Fin n → ℝ) {a b : Fin n} (hab : a ≠ b) : dot x (root a b) = x a - x b := by sorry
