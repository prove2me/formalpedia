-- Prove2me | Theorems.hex_52.hex_88.Thm_LateralTheory_E_E8_TwSec_sec_res
-- name    : LateralTheory.E.E8.TwSec.sec_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:48:24.123248+00:00
-- url     : https://prove2.me/theorems/5288b08b-2c08-5a77-a7f3-192ea02c0382
-- title:
--   Tw Sec: sec res
-- statement:
--   The Tw Sec construction uses the sec res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwSecKillCut.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwSecKillCut.lean#L33-L37

import Definitions.hex_a4.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_LeafSuppKillPfSec
import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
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

theorem LateralTheory.E.E8.TwSec.sec_res {R : Type} [CommRing R] (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R)) {V U : Scheme.{0}}
    (g : V ⟶ U) (t : M.obj Γ(U, ⊤)) :
    Sec.res g (ofRings.sec M U t) = ofRings.sec M V ((M.map (Scheme.Γ.map g.op)).hom t) := by sorry
