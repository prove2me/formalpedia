-- Prove2me | Theorems.hex_a7.hex_0c.Thm_LateralTheory_E_CompCut_goal_of
-- name    : LateralTheory.E.CompCut.goal_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:17:18.88353+00:00
-- url     : https://prove2.me/theorems/a70c3f49-6012-5bac-91ed-8c726cec8bf4
-- title:
--   Comp Cut: goal of
-- statement:
--   The Comp Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompCut.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompCut.lean#L20-L26

import Definitions.hex_58.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_BuildCut
import Definitions.hex_ec.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_CompCut
import Theorems.hex_25.hex_8c.Thm_LateralTheory_E_BuildCut_goal_of
import Theorems.hex_39.hex_e3.Thm_LateralTheory_E_CoverCut_goal_of
import Theorems.hex_86.hex_ad.Thm_LateralTheory_E_t_E2Cut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut
open LateralTheory LateralTheory.E LateralTheory.E.CompCut

theorem LateralTheory.E.CompCut.goal_of (hS : Sys) (hL : LocAC) (hN : NormAC) : Comp := by sorry
