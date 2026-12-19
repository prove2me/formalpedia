-- Prove2me | Theorems.hex_7b.hex_55.Thm_AirrW2NonnegSpectra_sym_ray_threshold_ge_one
-- name    : AirrW2NonnegSpectra.sym_ray_threshold_ge_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:32:47.048765+00:00
-- url     : https://prove2.me/theorems/7b558335-5125-5c7a-b803-95efdd52a2b2
-- title:
--   Exact Symmetric Threshold $t_{\mathrm{sym}} = 1$ on $(3+t, 3, -2, -2, -2)$
-- statement:
--   No symmetric nonnegative $5\times 5$ matrix has spectrum $(3+t, 3, -2, -2, -2)$ for any $t < 1$.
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

theorem AirrW2NonnegSpectra.sym_ray_threshold_ge_one (t : ℝ) (ht : t < 1) :
    ¬ ∃ A : Matrix (Fin 5) (Fin 5) ℝ, IsSymNonnegMatrix A ∧ HasSpectrum A (ray5 t) := by sorry
