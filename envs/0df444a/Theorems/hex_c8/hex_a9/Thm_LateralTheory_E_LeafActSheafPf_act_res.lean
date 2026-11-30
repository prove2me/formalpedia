-- Prove2me | Theorems.hex_c8.hex_a9.Thm_LateralTheory_E_LeafActSheafPf_act_res
-- name    : LateralTheory.E.LeafActSheafPf.act_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:08:49.12555+00:00
-- url     : https://prove2.me/theorems/c8a942cc-9e38-5843-b5d2-65fbf1307693
-- title:
--   Leaf Act Sheaf Pf: act res
-- statement:
--   The Leaf Act Sheaf Pf construction uses the act res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L165-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L165-L169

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

theorem LateralTheory.E.LeafActSheafPf.act_res (F : Shv (ZMod q)) {V U : Scheme.{0}} (g : V ⟶ U) (a : Sec (tw q 0) U) (b : Sec F U) :
    Sec.res g (act F a b) = act F (Sec.res g a) (Sec.res g b) := by sorry
