-- Prove2me | Theorems.hex_cf.hex_99.Thm_LateralTheory_E_TwistTrivial_TwTriv_of
-- name    : LateralTheory.E.TwistTrivial.TwTriv_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:03:28.988133+00:00
-- url     : https://prove2.me/theorems/cf99566c-98ca-40f7-b1ae-f6c33d2b36fc
-- title:
--   Twist Trivial: Tw Triv of
-- statement:
--   The Twist Trivial construction uses the Tw Triv of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwTrivPf.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwTrivPf.lean#L33-L42

import Definitions.hex_a0.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LCIsoPf
import Definitions.hex_4e.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_TwTrivPf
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
open LateralTheory LateralTheory.E LateralTheory.E.TwistTrivial

theorem LateralTheory.E.TwistTrivial.TwTriv_of (hM : Mul) : LateralTheory.E.LCIsoPf.TwTriv := by sorry
