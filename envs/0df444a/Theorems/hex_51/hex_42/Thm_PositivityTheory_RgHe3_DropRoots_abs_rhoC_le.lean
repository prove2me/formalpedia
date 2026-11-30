-- Prove2me | Theorems.hex_51.hex_42.Thm_PositivityTheory_RgHe3_DropRoots_abs_rhoC_le
-- name    : PositivityTheory.RgHe3.DropRoots.abs_rhoC_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:34:29.927229+00:00
-- url     : https://prove2.me/theorems/51429e4a-1997-570b-8ff3-6ec824730c99
-- title:
--   Drop Roots: abs rho C le
-- statement:
--   The Drop Roots construction uses the abs rho C le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RhoAbsoluteBounds/AbsRhoCLe.lean#L12-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/RhoAbsoluteBounds/AbsRhoCLe.lean#L12-L21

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

theorem PositivityTheory.RgHe3.DropRoots.abs_rhoC_le {n : ℕ} (ε : Fin n → Bool) (a : Fin n) : |rhoC ε a| ≤ (n : ℝ) / 2 := by sorry
