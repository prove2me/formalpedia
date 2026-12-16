-- Prove2me | Theorems.hex_d1.hex_f5.Thm_Sublemma_MSE_mse_2076778
-- name    : Sublemma.MSE.mse_2076778
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:28.223145+00:00
-- url     : https://prove2.me/theorems/d1f58f96-e376-54c7-847f-7f201f078b92
-- title:
--   Tiling the integer lattice by five-cell translates
-- statement:
--   Show that every point of $\mathbb Z^2$ has a unique representation as a point of $\{(0,0),(1,0),(2,0),(0,1),(1,1)\}$ plus $i(2,1)+j(-1,2)$ for integers $i,j$.
-- source:
--   https://math.stackexchange.com/questions/2076778

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Definitions.hex_d4.hex_70.Def_Sublemma_Defs_mse_2076778

set_option autoImplicit false

open Sublemma.Defs.mse_2076778
open Problem

namespace Sublemma.MSE
theorem mse_2076778 : ∀ x y : ℤ,
    ∃! z : Fin 5 × ℤ × ℤ, place z.1 z.2.1 z.2.2 = (x,y) := by sorry
end Sublemma.MSE
