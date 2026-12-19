-- Prove2me | Theorems.hex_7e.hex_0e.Thm_Sublemma_OEIS_oeis_a257839
-- name    : Sublemma.OEIS.oeis_a257839
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:02.828207+00:00
-- url     : https://prove2.me/theorems/7e0ef1bf-7997-54c9-90db-504bc7f2bb7a
-- title:
--   Sublemma.OEIS.oeis_a257839
-- statement:
--   Sublemma.OEIS.oeis_a257839
-- source:
--   https://oeis.org/A257839

import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Definitions.hex_35.hex_33.Def_Sublemma_Rem_oeis_a257839

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a257839 :
    ∀ n : ℕ, 2 < n → A257839 n = n / 4 + 1 ∨ A257839 n = n / 4 + 2 := by sorry
end Sublemma.OEIS
