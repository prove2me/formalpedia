-- Prove2me | Theorems.hex_c0.hex_b3.Thm_LateralTheory_E_LeafActSheafPf_sec_smul0
-- name    : LateralTheory.E.LeafActSheafPf.sec_smul0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:08:44.261867+00:00
-- url     : https://prove2.me/theorems/c0b36841-b1a4-5fd7-a59a-9c1555ad21f2
-- title:
--   Leaf Act Sheaf Pf: sec smul0
-- statement:
--   The Leaf Act Sheaf Pf construction uses the sec smul0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L78-L80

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

theorem LateralTheory.E.LeafActSheafPf.sec_smul0 {U : Scheme.{0}} (c : ULift.{1} (ZMod q)) (x : (twF q 0).obj Γ(U, ⊤)) :
    ofRings.sec (twF q 0) U (c • x) = c • ofRings.sec (twF q 0) U x := by sorry
