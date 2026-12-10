-- Prove2me | Theorems.hex_cf.hex_85.Thm_Golovanov2026ParallelSum_adjugate_parallelSum
-- name    : Golovanov2026ParallelSum.adjugate_parallelSum
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:43:39.269564+00:00
-- url     : https://prove2.me/theorems/cf859884-86fc-52c1-b9fb-74d843c1a64d
-- title:
--   Proposition 4.2: adjugate of a parallel sum
-- statement:
--   Over a commutative ring, if det(A + C) is a unit then det(A + C) adj(A (A + C)^-1 C) = det A adj C + det C adj A.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Proposition 4.2

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem adjugate_parallelSum {m : ℕ} {R : Type*} [CommRing R] (A C : Matrix (Fin m) (Fin m) R)
    (hS : IsUnit (A + C).det) :
    (A + C).det • adjugate (A * (A + C)⁻¹ * C) = A.det • adjugate C + C.det • adjugate A := by sorry

end Golovanov2026ParallelSum
