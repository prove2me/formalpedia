-- Prove2me | Theorems.hex_b1.hex_c2.Thm_LateralTheory_E_PartCPfSplit_PartC_of
-- name    : LateralTheory.E.PartCPfSplit.PartC_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:10:21.729351+00:00
-- url     : https://prove2.me/theorems/b1c22683-6b15-5947-97e5-5bc02b8d9db0
-- title:
--   Part CPf Split: Part C of
-- statement:
--   The Part CPf Split construction uses the Part C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPfSplit.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPfSplit.lean#L40-L42

import Definitions.hex_5b.hex_25.Def_Development_EtaleCohomology_EtaleSheaves_PartCPf
import Definitions.hex_45.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_PartCPfSplit
import Theorems.hex_d6.hex_17.Thm_LateralTheory_E_PartCPf_PartC_of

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

theorem LateralTheory.E.PartCPfSplit.PartC_of (hLoc : LateralTheory.E.HensCut.LocAIC) (hMS : LateralTheory.E.HensCut.MonicSplits) (hIP : LateralTheory.E.HensCut.IdemPart)
    (hA : LateralTheory.E.PartDiagCut.PartA) (hl : LateralTheory.E.PartCPf.Lift) : LateralTheory.E.PartDiagCut.PartC := by sorry
