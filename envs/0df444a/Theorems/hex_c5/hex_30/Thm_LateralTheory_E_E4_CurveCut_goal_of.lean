-- Prove2me | Theorems.hex_c5.hex_30.Thm_LateralTheory_E_E4_CurveCut_goal_of
-- name    : LateralTheory.E.E4.CurveCut.goal_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:30.022134+00:00
-- url     : https://prove2.me/theorems/c530f7f9-319e-5f67-b09d-fefface10b92
-- title:
--   Curve Cut: goal of
-- statement:
--   The Curve Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCurveCut.lean#L58-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCurveCut.lean#L58-L93

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_06.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveCut
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E4 LateralTheory.E.E4.CurveCut
open LateralTheory.E.E4

theorem LateralTheory.E.E4.CurveCut.goal_of (hH0 : H0TwistOverClosedField) (hMV : LeafMV) (hCov : LeafCover) : LeafCurve := by sorry
