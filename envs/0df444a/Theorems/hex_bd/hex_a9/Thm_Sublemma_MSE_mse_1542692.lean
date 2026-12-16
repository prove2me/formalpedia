-- Prove2me | Theorems.hex_bd.hex_a9.Thm_Sublemma_MSE_mse_1542692
-- name    : Sublemma.MSE.mse_1542692
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T20:54:08.183316+00:00
-- url     : https://prove2.me/theorems/bda928c4-b29b-5ea8-8c2d-9d8306f85d53
-- title:
--   Telescoping areas with total one
-- statement:
--   For $a_i=1/((i+1)(i+2))$, show that $\sum_{i=0}^{n-1}a_i=1-1/(n+1)$ and $\sum_{i=0}^{\infty}a_i=1$.
-- source:
--   https://math.stackexchange.com/questions/1542692

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_8f.hex_3f.Def_Sublemma_Defs_mse_1542692

set_option autoImplicit false

open Sublemma.Defs.mse_1542692
open Problem

namespace Sublemma.MSE
theorem mse_1542692 : (∀ n : ℕ, ∑ i ∈ Finset.range n, area i = 1-1/((n:ℝ)+1)) ∧
    HasSum area 1 := by sorry
end Sublemma.MSE
