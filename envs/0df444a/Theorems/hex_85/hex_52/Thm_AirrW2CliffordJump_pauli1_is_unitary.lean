-- Prove2me | Theorems.hex_85.hex_52.Thm_AirrW2CliffordJump_pauli1_is_unitary
-- name    : AirrW2CliffordJump.pauli1_is_unitary
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:43:35.564594+00:00
-- url     : https://prove2.me/theorems/85526859-67d3-5aff-8fff-d0c6c32996f1
-- title:
--   Unitarity of Single-Qubit Pauli Matrices
-- statement:
--   All four single-qubit Pauli matrices $I, X, Y, Z$ satisfy $P^\dagger P = I_2$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-4Z1A3S8MS68DYT0X`](https://airr.science/papers/ARR-2026-4Z1A3S8MS68DYT0X/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4Z1A3S8MS68DYT0X, https://airr.science/papers/ARR-2026-4Z1A3S8MS68DYT0X/

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_9c.Def_AirrW2CliffordJump

open Matrix
open AirrW2CliffordJump

theorem AirrW2CliffordJump.pauli1_is_unitary (k : Fin 4) : IsUnitary (pauli1 k) := by sorry
