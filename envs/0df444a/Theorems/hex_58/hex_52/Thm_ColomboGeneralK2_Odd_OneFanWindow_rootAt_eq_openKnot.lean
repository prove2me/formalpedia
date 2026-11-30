-- Prove2me | Theorems.hex_58.hex_52.Thm_ColomboGeneralK2_Odd_OneFanWindow_rootAt_eq_openKnot
-- name    : ColomboGeneralK2.Odd.OneFanWindow.rootAt_eq_openKnot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:42:47.174999+00:00
-- url     : https://prove2.me/theorems/5852376c-ebcc-4e40-97f0-84774fde500a
-- title:
--   One Fan Window: root At eq open Knot
-- statement:
--   The One Fan Window construction uses the root At eq open Knot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L497-L500
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddOneFanMinors.lean#L497-L500

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}

theorem ColomboGeneralK2.Odd.OneFanWindow.rootAt_eq_openKnot (W : OneFanWindow D) (n : Nat)
    (hn : W.rho + n < 4 * m - 2) :
    W.rootAt n = D.openKnot ⟨W.rho + n, hn⟩ := by sorry
