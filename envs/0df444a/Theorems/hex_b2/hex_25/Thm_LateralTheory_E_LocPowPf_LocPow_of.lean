-- Prove2me | Theorems.hex_b2.hex_25.Thm_LateralTheory_E_LocPowPf_LocPow_of
-- name    : LateralTheory.E.LocPowPf.LocPow_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:40.744325+00:00
-- url     : https://prove2.me/theorems/b2255a70-774e-5c5e-86ed-7993d18d75cd
-- title:
--   Loc Pow Pf: Loc Pow of
-- statement:
--   The Loc Pow Pf construction uses the Loc Pow of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocPowPf.lean#L24-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocPowPf.lean#L24-L48

import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
import Definitions.hex_10.hex_29.Def_Development_EtaleCohomology_EtaleSheaves_LocPowPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.LocPowPf

theorem LateralTheory.E.LocPowPf.LocPow_of : LateralTheory.E.AugBijPf.LocPow := by sorry
