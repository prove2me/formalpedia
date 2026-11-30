-- Prove2me | Theorems.hex_b8.hex_08.Thm_LateralTheory_E_PartCPfSplit_split_of
-- name    : LateralTheory.E.PartCPfSplit.split_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:17.234316+00:00
-- url     : https://prove2.me/theorems/b8082b54-347f-5b43-b8bc-58c1f8137292
-- title:
--   Part CPf Split: split of
-- statement:
--   The Part CPf Split construction uses the split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPfSplit.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPfSplit.lean#L8-L38

import Definitions.hex_5b.hex_25.Def_Development_EtaleCohomology_EtaleSheaves_PartCPf
import Definitions.hex_45.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_PartCPfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial LateralTheory.E.PartDiagCut GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PartCPfSplit

theorem LateralTheory.E.PartCPfSplit.split_of (hLoc : LateralTheory.E.HensCut.LocAIC) (hMS : LateralTheory.E.HensCut.MonicSplits) : LateralTheory.E.PartCPf.Split := by sorry
