-- Prove2me | Theorems.hex_5f.hex_9a.Thm_ColomboGeneralK2_Odd_OneFanWindow_rightFull_minor_pos
-- name    : ColomboGeneralK2.Odd.OneFanWindow.rightFull_minor_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:54:20.584232+00:00
-- url     : https://prove2.me/theorems/5f9ae6aa-992e-4f5a-a382-65261442c85c
-- title:
--   One Fan Window: right Full minor pos
-- statement:
--   The supported full right one-fan minor is positive.  Expansion in its
--   last column has a single nonzero term, at the last row; the corner sign is
--   even and the remaining leading cofactor is a small right window.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L369-L480
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddTwoFanLargeSeam.lean#L369-L480

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.rightFull_minor_pos (D : TwoFanData m) :
    0 < (rightFullWindow D).minor := by sorry
