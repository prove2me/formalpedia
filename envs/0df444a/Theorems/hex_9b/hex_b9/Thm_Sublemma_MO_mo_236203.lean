-- Prove2me | Theorems.hex_9b.hex_b9.Thm_Sublemma_MO_mo_236203
-- name    : Sublemma.MO.mo_236203
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:36:26.230494+00:00
-- url     : https://prove2.me/theorems/9bb9c520-45d6-55fa-b62e-1298b9286674
-- title:
--   The properties of Pos
-- statement:
--   # The properties of Pos
--
--   Source: https://mathoverflow.net/questions/236203
--   Credit: @zarnab222-dev
--
--   For f from the positive integers to the naturals the source defines
--   Pos(f)(n) = |{x <= n : f(x) = f(n)}| and asserts: One can show that Pos(Pos(Pos(f))) = Pos(f)
--   for all f. This states that assertion in full. Functions are modelled as f : ℕ → ℕ whose value
--   at 0 is never used: Pos only counts x in Finset.Icc 1 n, and the identity is claimed at every
--   positive integer n.
-- source:
--   https://mathoverflow.net/questions/236203

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Sublemma_Rem_mo_236203

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_236203 : ∀ f : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → Pos (Pos (Pos f)) n = Pos f n := by sorry
end Sublemma.MO
