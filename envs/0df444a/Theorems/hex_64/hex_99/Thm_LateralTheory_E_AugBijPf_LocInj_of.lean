-- Prove2me | Theorems.hex_64.hex_99.Thm_LateralTheory_E_AugBijPf_LocInj_of
-- name    : LateralTheory.E.AugBijPf.LocInj_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:07:40.712273+00:00
-- url     : https://prove2.me/theorems/649912d3-ad4f-4d64-b9d0-0207ab21ce5c
-- title:
--   Aug Bij Pf: Loc Inj of
-- statement:
--   The Aug Bij Pf construction uses the Loc Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L144-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L144-L168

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

theorem LateralTheory.E.AugBijPf.LocInj_of (hR : Root) (hL : SecLoc) (hE : GenEq) : LocInj := by sorry
