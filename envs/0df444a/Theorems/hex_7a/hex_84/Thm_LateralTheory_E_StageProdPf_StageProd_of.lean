-- Prove2me | Theorems.hex_7a.hex_84.Thm_LateralTheory_E_StageProdPf_StageProd_of
-- name    : LateralTheory.E.StageProdPf.StageProd_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:07.660984+00:00
-- url     : https://prove2.me/theorems/7a8463b2-12e0-504d-9ff6-300147a01a78
-- title:
--   Stage Prod Pf: Stage Prod of
-- statement:
--   The Stage Prod Pf construction uses the Stage Prod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StageProdPf.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StageProdPf.lean#L15-L23

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_3d.hex_48.Def_Development_EtaleCohomology_EtaleSheaves_StageProdPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.StageProdPf
open LateralTheory.E.PartDiagCut

theorem LateralTheory.E.StageProdPf.StageProd_of (hloc : LateralTheory.E.HensCut.LocAIC) : LateralTheory.E.PartDiagCut.StageProd := by sorry
