-- Prove2me | Theorems.hex_80.hex_57.Thm_Sublemma_MO_mo_224341
-- name    : Sublemma.MO.mo_224341
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:23.572438+00:00
-- url     : https://prove2.me/theorems/8057753a-874a-581d-a90c-f49c7f2aaabd
-- title:
--   A trace-zero quadratic form on sign pairs
-- statement:
--   For real $a,b$, show that $ax^2+2bxy-ay^2$ is nonnegative on at least two of the four pairs $(x,y)\in\{-1,1\}^2$, and on exactly two if $b\ne0$.
-- source:
--   https://mathoverflow.net/questions/224341

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_e4.hex_a9.Def_Sublemma_Defs_mo_224341

set_option autoImplicit false

open Sublemma.Defs.mo_224341
open Problem

namespace Sublemma.MO
theorem mo_224341 : ∀ a b : ℝ, 2 ≤ count a b ∧ (b ≠ 0 → count a b = 2) := by sorry
end Sublemma.MO
