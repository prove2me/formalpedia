-- Prove2me | Theorems.hex_be.hex_2f.Thm_LateralTheory_E_E4_killFirst_X
-- name    : LateralTheory.E.E4.killFirst_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:45:37.668004+00:00
-- url     : https://prove2.me/theorems/be2f6f56-f7ca-5821-93d4-01c0024002cf
-- title:
--   E4: kill First X
-- statement:
--   The E4 construction uses the kill First X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfD.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfD.lean#L11-L13

import Definitions.hex_b6.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfC
import Definitions.hex_f8.hex_6c.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open MvPolynomial

theorem LateralTheory.E.E4.killFirst_X (k : Type) [Field k] (s j : ℕ) (i : Fin s) :
    killFirst k s j (X i) = if i.val < j then 0 else X i := by sorry
