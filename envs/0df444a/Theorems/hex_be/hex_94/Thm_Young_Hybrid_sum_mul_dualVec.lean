-- Prove2me | Theorems.hex_be.hex_94.Thm_Young_Hybrid_sum_mul_dualVec
-- name    : Young.Hybrid.sum_mul_dualVec
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.48886+00:00
-- url     : https://prove2.me/theorems/be94189c-6429-580d-99ae-a3c59b1ce1f9
-- title:
--   Bilinear identity for the duality principle
-- statement:
--   The bilinear identity $\sum _x \alpha _x (dual \beta )_x = \sum _{q,\chi ,\theta } \int  \beta  (primal \alpha )$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Duality`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Duality.lean#L170-L187

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {k : ℕ}

theorem Young.Hybrid.sum_mul_dualVec (Qs : Finset ℕ) (T N : ℝ) {Λ : Kern k}
    (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (α : ℕ × ℕ → ℂ) (β : Coef k)
    (hβ : ∀ q χ θ, Continuous (β q χ θ)) :
    ∑ x ∈ pairs N, α x * dualVec Qs k T Λ β x =
      fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, β q χ θ t * primalSum N α Λ q χ θ t) := by sorry
