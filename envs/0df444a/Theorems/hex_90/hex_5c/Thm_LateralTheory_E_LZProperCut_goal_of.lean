-- Prove2me | Theorems.hex_90.hex_5c.Thm_LateralTheory_E_LZProperCut_goal_of
-- name    : LateralTheory.E.LZProperCut.goal_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:13:58.486271+00:00
-- url     : https://prove2.me/theorems/905c1777-3a54-57fe-84f9-6a6a95d7738d
-- title:
--   LZProper Cut: goal of
-- statement:
--   The LZProper Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZProperCut.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LZProperCut.lean#L46-L51

import Definitions.hex_1d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_LineZeroCut
import Definitions.hex_66.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LZProperCut
import Theorems.hex_44.hex_54.Thm_LateralTheory_E_LineZeroCut_goal_of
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
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.LineZeroCut
open LateralTheory LateralTheory.E LateralTheory.E.LZProperCut

theorem LateralTheory.E.LZProperCut.goal_of (hR : LZReduce) (hS : LZStein) (hH : LZHensFinite) (hP : LZPreimage) (hF : LZFibre) :
    LateralTheory.E.LineZeroCut.LZProper := by sorry
