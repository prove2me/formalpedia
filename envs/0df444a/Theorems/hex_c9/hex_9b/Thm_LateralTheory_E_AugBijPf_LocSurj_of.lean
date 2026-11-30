-- Prove2me | Theorems.hex_c9.hex_9b.Thm_LateralTheory_E_AugBijPf_LocSurj_of
-- name    : LateralTheory.E.AugBijPf.LocSurj_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:31.908506+00:00
-- url     : https://prove2.me/theorems/c99be547-e2de-59b6-8454-7b94a4573bf1
-- title:
--   Aug Bij Pf: Loc Surj of
-- statement:
--   The Aug Bij Pf construction uses the Loc Surj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L63-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L63-L86

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf

theorem LateralTheory.E.AugBijPf.LocSurj_of (hR : Root) : LocSurj := by sorry
