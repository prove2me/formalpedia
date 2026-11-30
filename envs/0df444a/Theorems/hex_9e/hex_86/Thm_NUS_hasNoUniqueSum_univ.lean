-- Prove2me | Theorems.hex_9e.hex_86.Thm_NUS_hasNoUniqueSum_univ
-- name    : NUS.hasNoUniqueSum_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:15:08.723078+00:00
-- url     : https://prove2.me/theorems/9e8683e9-5880-4c9e-bb58-6774ecab0aeb
-- title:
--   NUS: has No Unique Sum univ
-- statement:
--   For odd `p`, the whole of `𝔽_p` has no unique sum: replace `{a, b}` by
--   `{a + 1, b - 1}`, or by `{b + 1, a - 1}` in the degenerate case `b = a + 1`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Defs.lean#L83-L117
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Defs.lean#L83-L117

import Mathlib
import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
set_option autoImplicit false
open NUS
open Finset
variable {G : Type*} [AddCommGroup G]

theorem NUS.hasNoUniqueSum_univ (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    HasNoUniqueSum (univ : Finset (ZMod p)) := by sorry
