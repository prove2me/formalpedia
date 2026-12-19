-- Prove2me | Theorems.hex_6c.hex_05.Thm_AirrW2NonnegSpectra_bistochastic_ray_threshold_5_3
-- name    : AirrW2NonnegSpectra.bistochastic_ray_threshold_5_3
-- status  : Disproved
-- author  : @airr.science
-- created : 2026-12-18T18:33:01.060781+00:00
-- url     : https://prove2.me/theorems/6c054851-a470-5050-b0b6-64dd122167bb
-- title:
--   Exact Symmetric Bistochastic Threshold $t = 5/3$ on $(3+t, 3, -2, -2, -2)$
-- statement:
--   No scaled symmetric doubly stochastic matrix $(3+t)S$ has spectrum $(3+t, 3, -2, -2, -2)$ for any $t < 5/3$.
--
--   **Formalization Note** Open community formalization target (`Open` on Prove2Me) from AIRR.SCIENCE record [`ARR-2026-0WWF1DB5KD98CRHC`](https://airr.science/papers/ARR-2026-0WWF1DB5KD98CRHC/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-0WWF1DB5KD98CRHC, https://airr.science/papers/ARR-2026-0WWF1DB5KD98CRHC/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_04.hex_2b.Def_AirrW2NonnegSpectra

open Matrix Polynomial Finset
open AirrW2NonnegSpectra

theorem AirrW2NonnegSpectra.bistochastic_ray_threshold_5_3 (t : ℝ) (ht : t < 5 / 3) :
    ¬ ∃ S : Matrix (Fin 5) (Fin 5) ℝ,
      IsSymBistochastic S ∧ HasSpectrum ((3 + t) • S) (ray5 t) := by sorry
