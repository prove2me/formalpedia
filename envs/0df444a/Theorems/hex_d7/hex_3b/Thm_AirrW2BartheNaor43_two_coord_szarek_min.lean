-- Prove2me | Theorems.hex_d7.hex_3b.Thm_AirrW2BartheNaor43_two_coord_szarek_min
-- name    : AirrW2BartheNaor43.two_coord_szarek_min
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:36.969996+00:00
-- url     : https://prove2.me/theorems/d73b2012-cb89-5ea5-90c6-0a0e512a338c
-- title:
--   Two-Coordinate Szarek Diagonal Minimum for $p \ge 2$
-- statement:
--   Warm-up: prove $(|a_1|^p + |a_2|^p)^{1/p} \ge 2^{1/p - 1/2}$ for all $p \ge 2$ and $a_1^2 + a_2^2 = 1$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-1WNJQATQEY9Y384V`](https://airr.science/papers/ARR-2026-1WNJQATQEY9Y384V/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-1WNJQATQEY9Y384V, https://airr.science/papers/ARR-2026-1WNJQATQEY9Y384V/

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_5f.hex_bb.Def_AirrW2BartheNaor43

open Real Finset MeasureTheory
open AirrW2BartheNaor43

theorem AirrW2BartheNaor43.two_coord_szarek_min (p a1 a2 : ℝ) (hp : 2 ≤ p) (hunit : a1 ^ 2 + a2 ^ 2 = 1) :
    (2 : ℝ) ^ (1 / p - 1 / 2) ≤ (|a1| ^ p + |a2| ^ p) ^ (1 / p) := by sorry
