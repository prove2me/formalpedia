-- Prove2me | Theorems.hex_84.hex_0a.Thm_Sublemma_OEIS_oeis_a007675
-- name    : Sublemma.OEIS.oeis_a007675
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:28.750483+00:00
-- url     : https://prove2.me/theorems/840a0c2d-08d4-5651-8e3c-617e8e5d49e6
-- title:
--   A007675: Numbers m such that m, m+1 and m+2 are squarefree.
-- statement:
--   # A007675: Numbers m such that m, m+1 and m+2 are squarefree.
--
--   Source: https://oeis.org/A007675
--   Credit: @Nealanio
--
--   State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
--   Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-- source:
--   https://oeis.org/A007675

import Mathlib
import Definitions.hex_47.hex_fe.Def_Sublemma_Rem_oeis_A007675

set_option autoImplicit false

open Problem
local notation "primorial" => Problem.primorial

namespace Sublemma.OEIS
theorem oeis_a007675 : ∀ p : ℕ, Nat.Prime p →
    Squarefree (primorial p - 1) ∧ Squarefree (primorial p) ∧
      Squarefree (primorial p + 1) := by sorry
end Sublemma.OEIS
