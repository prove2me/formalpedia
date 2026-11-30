-- Prove2me | Theorems.hex_95.hex_0a.Thm_LateralTheory_E_AugBijPf_ZarPow_of
-- name    : LateralTheory.E.AugBijPf.ZarPow_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:40.752691+00:00
-- url     : https://prove2.me/theorems/950a6395-f2ec-5765-ab95-912299acc3d8
-- title:
--   Aug Bij Pf: Zar Pow of
-- statement:
--   The Aug Bij Pf construction uses the Zar Pow of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L218-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean#L218-L231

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

theorem LateralTheory.E.AugBijPf.ZarPow_of (hL : LocPow) : ZarPow := by sorry
