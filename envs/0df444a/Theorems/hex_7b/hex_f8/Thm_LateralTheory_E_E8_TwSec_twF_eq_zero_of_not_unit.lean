-- Prove2me | Theorems.hex_7b.hex_f8.Thm_LateralTheory_E_E8_TwSec_twF_eq_zero_of_not_unit
-- name    : LateralTheory.E.E8.TwSec.twF_eq_zero_of_not_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:18.103506+00:00
-- url     : https://prove2.me/theorems/7bf8aaa2-6f20-40f9-8061-f037c5440168
-- title:
--   Tw Sec: tw F eq zero of not unit
-- statement:
--   The Tw Sec construction uses the tw F eq zero of not unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPtPf.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwPtPf.lean#L21-L26

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_d2.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPtPf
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
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec

theorem LateralTheory.E.E8.TwSec.twF_eq_zero_of_not_unit {q : ℕ} (j : ℤ) {A : CommRingCat.{0}} (hq : ¬ IsUnit (q : A)) (t : (twF q j).obj A) :
    t = 0 := by sorry
