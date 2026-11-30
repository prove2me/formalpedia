-- Prove2me | Theorems.hex_a6.hex_88.Thm_LateralTheory_E_LocSHPf_LocSH_of
-- name    : LateralTheory.E.LocSHPf.LocSH_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:11.192909+00:00
-- url     : https://prove2.me/theorems/a6886af9-3680-41c8-b12c-6b40d8985248
-- title:
--   Loc SHPf: Loc SH of
-- statement:
--   The Loc SHPf construction uses the Loc SH of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSHPf.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocSHPf.lean#L78-L82

import Definitions.hex_9e.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ZarLocalPf
import Definitions.hex_5c.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LocSHPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocSHPf

theorem LateralTheory.E.LocSHPf.LocSH_of : LateralTheory.E.ZarLocalPf.LocSH := by sorry
