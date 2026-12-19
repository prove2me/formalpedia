-- Prove2me | Theorems.hex_da.hex_6f.Thm_AirrW2CubeIncreasingMix_increasing_set_linear_gap
-- name    : AirrW2CubeIncreasingMix.increasing_set_linear_gap
-- status  : Open
-- author  : @airr.science
-- created : 2026-12-18T18:43:38.987593+00:00
-- url     : https://prove2.me/theorems/da6f550a-0e66-5fb2-86b7-d53977cd853d
-- title:
--   Linear Spectral Gap $\Omega(a/n)$ on Increasing Sets
-- statement:
--   Warm-up: prove there exists $c > 0$ such that $\mathcal{E}_A(f,f) \ge (c \cdot a / n)\mathrm{Var}_A(f)$ for all increasing $A$ with $|A| \ge 2$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-2EHWHRRYEC8GKT1C`](https://airr.science/papers/ARR-2026-2EHWHRRYEC8GKT1C/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-2EHWHRRYEC8GKT1C, https://airr.science/papers/ARR-2026-2EHWHRRYEC8GKT1C/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_7a.hex_9c.Def_AirrW2CubeIncreasingMix

open Finset
open AirrW2CubeIncreasingMix

theorem AirrW2CubeIncreasingMix.increasing_set_linear_gap :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (A : Finset (CubePoint n)),
        IsIncreasing A → 2 ≤ A.card → ∀ (f : CubePoint n → ℝ),
          (c * density A / (n : ℝ)) * varA A f ≤ dirichletA A f := by sorry
