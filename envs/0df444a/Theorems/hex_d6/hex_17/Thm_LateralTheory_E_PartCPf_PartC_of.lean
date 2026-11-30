-- Prove2me | Theorems.hex_d6.hex_17.Thm_LateralTheory_E_PartCPf_PartC_of
-- name    : LateralTheory.E.PartCPf.PartC_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:00:14.197409+00:00
-- url     : https://prove2.me/theorems/d617c7ec-0b6d-565a-b04c-a2e871d42644
-- title:
--   Part CPf: Part C of
-- statement:
--   The Part CPf construction uses the Part C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPf.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartCPf.lean#L37-L45

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_5b.hex_25.Def_Development_EtaleCohomology_EtaleSheaves_PartCPf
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
open LateralTheory LateralTheory.E LateralTheory.E.PartCPf

theorem LateralTheory.E.PartCPf.PartC_of (hs : Split) (hi : Idem) (hl : Lift) : LateralTheory.E.PartDiagCut.PartC := by sorry
