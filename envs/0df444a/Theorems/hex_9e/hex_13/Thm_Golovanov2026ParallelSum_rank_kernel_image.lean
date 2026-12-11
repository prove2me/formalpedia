-- Prove2me | Theorems.hex_9e.hex_13.Thm_Golovanov2026ParallelSum_rank_kernel_image
-- name    : Golovanov2026ParallelSum.rank_kernel_image
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:40:28.910547+00:00
-- url     : https://prove2.me/theorems/9e13cf2e-e4bc-5766-abbd-5c700b8fd806
-- title:
--   Lemma 2.1: kernel, image and rank of a parallel sum
-- statement:
--   Over any field, if N + C is invertible and nu = Par(N, C), then ker nu = ker N (+) ker C (a direct sum), im nu = im N cap im C, rank nu + m = rank N + rank C, and if N and C are nilpotent then rank nu <= m - 2.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Lemma 2.1

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem rank_kernel_image {F : Type*} [Field F] {m : ℕ} (N C : Matrix (Fin m) (Fin m) F) (hS : IsUnit (N + C)) :
    LinearMap.ker (parallelSum N C).mulVecLin =
        LinearMap.ker N.mulVecLin ⊔ LinearMap.ker C.mulVecLin ∧
      Disjoint (LinearMap.ker N.mulVecLin) (LinearMap.ker C.mulVecLin) ∧
      LinearMap.range (parallelSum N C).mulVecLin =
        LinearMap.range N.mulVecLin ⊓ LinearMap.range C.mulVecLin ∧
      (parallelSum N C).rank + m = N.rank + C.rank ∧
      (IsNilpotent N → IsNilpotent C → (parallelSum N C).rank ≤ m - 2) := by sorry

end Golovanov2026ParallelSum
