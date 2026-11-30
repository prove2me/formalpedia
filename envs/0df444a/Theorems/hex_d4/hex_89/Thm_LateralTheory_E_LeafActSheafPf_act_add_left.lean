-- Prove2me | Theorems.hex_d4.hex_89.Thm_LateralTheory_E_LeafActSheafPf_act_add_left
-- name    : LateralTheory.E.LeafActSheafPf.act_add_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:08:43.970843+00:00
-- url     : https://prove2.me/theorems/d489e142-57a8-5d32-8001-9531993fe95b
-- title:
--   Leaf Act Sheaf Pf: act add left
-- statement:
--   The Leaf Act Sheaf Pf construction uses the act add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L137-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L137-L144

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafActSheafPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitActPfAug LateralTheory.E.LeafUnitPairPf LateralTheory.E.LeafUnitActPf
variable {q : ℕ}

theorem LateralTheory.E.LeafActSheafPf.act_add_left (F : Shv (ZMod q)) {U : Scheme.{0}} (a₁ a₂ : Sec (tw q 0) U) (b : Sec F U) :
    act F (a₁ + a₂) b = act F a₁ b + act F a₂ b := by sorry
