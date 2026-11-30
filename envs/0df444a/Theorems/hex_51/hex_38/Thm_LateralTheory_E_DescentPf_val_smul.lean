-- Prove2me | Theorems.hex_51.hex_38.Thm_LateralTheory_E_DescentPf_val_smul
-- name    : LateralTheory.E.DescentPf.val_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:29:10.683539+00:00
-- url     : https://prove2.me/theorems/5138b5e5-b2ef-5f4d-9e10-19c9a57f49a2
-- title:
--   Descent Pf: val smul
-- statement:
--   The Descent Pf construction uses the val smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescentPf.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescentPf.lean#L12-L17

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_33.hex_32.Def_Development_EtaleCohomology_EtaleSheaves_DescentPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.DescentPf

theorem LateralTheory.E.DescentPf.val_smul {q : ℕ} [NeZero q] (i : ℤ) {U : Scheme.{0}} (c : ZMod q) (x : Sec (tw q i) U) :
    c.val • x = (ULift.up c : ULift.{1} (ZMod q)) • x := by sorry
