-- Prove2me | Theorems.hex_d6.hex_8a.Thm_Sublemma_MO_mo_106862
-- name    : Sublemma.MO.mo_106862
-- status  : Disproved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:24.089309+00:00
-- url     : https://prove2.me/theorems/d68a5ee0-2cb3-5638-b4f9-c9cac9b8a3ff
-- title:
--   A truncated grid cover can miss a finite-area set
-- statement:
--   For a planar set of finite area defined by finitely many inequalities $p(x,y)\ge0$ with integer coefficients, must the union of the closed grid squares of side $1/k$ inside $[-k,k]^2$ meeting the set have area at least that of the set for every integer $k\ge1$?
-- source:
--   https://mathoverflow.net/questions/106862

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum
import Definitions.hex_90.hex_04.Def_Sublemma_Defs_mo_106862

set_option autoImplicit false

open Sublemma.Defs.mo_106862
open Problem

namespace Sublemma.MO
theorem mo_106862 : ∀ (P : List (List (ℤ × ℕ × ℕ))),
      MeasureTheory.volume (semialgSet P) < ⊤ →
      ∀ k : ℕ, 1 ≤ k →
        MeasureTheory.volume (semialgSet P) ≤
          MeasureTheory.volume (truncatedGridCover (semialgSet P) k) := by sorry
end Sublemma.MO
