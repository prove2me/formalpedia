-- Prove2me | Theorems.hex_91.hex_a7.Thm_AirrW2StarMonogamy_socp_star_duality_equiv
-- name    : AirrW2StarMonogamy.socp_star_duality_equiv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:39.224484+00:00
-- url     : https://prove2.me/theorems/91a7c517-12b5-5b6a-8d97-301aa40e1da5
-- title:
--   Exact Rotated-SOCP Star-Monogamy Duality
-- statement:
--   Prove $x \in \mathcal{M}_k^\downarrow \iff \forall w \ge 0,\ \sum_j w_j x_j \le \lambda^*(w)$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-1HPCTNM8W29W0V4P`](https://airr.science/papers/ARR-2026-1HPCTNM8W29W0V4P/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-1HPCTNM8W29W0V4P, https://airr.science/papers/ARR-2026-1HPCTNM8W29W0V4P/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Definitions.hex_1c.hex_dd.Def_AirrW2StarMonogamy

open Finset
open AirrW2StarMonogamy

theorem AirrW2StarMonogamy.socp_star_duality_equiv (k : ℕ) (hk : 1 ≤ k) (x : Fin k → ℝ) (hx : ∀ j, 0 ≤ x j) :
    InStarMonogamyBody x ↔
      ∀ w : Fin k → ℝ, (∀ j, 0 ≤ w j) → ∑ j : Fin k, w j * x j ≤ lambdaStar w := by sorry
