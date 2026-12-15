-- Prove2me | Theorems.hex_d6.hex_c5.Thm_Young_Hybrid_two_norm_fam_le
-- name    : Young.Hybrid.two_norm_fam_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.791986+00:00
-- url     : https://prove2.me/theorems/d6c5d9a9-fe50-5fc9-b54e-06f2ef6e85de
-- title:
--   Cauchy-Schwarz with a parameter for family sums
-- statement:
--   Cauchy–Schwarz in the form $2|\sum \int  \beta  S| \le  c \sum \int |\beta |^2 + (1/c) \sum \int |S|^2$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Duality`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Duality.lean#L196-L219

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

theorem Young.Hybrid.two_norm_fam_le (Qs : Finset ℕ) (T : ℝ) (β S : Coef k)
    (hβ : ∀ q χ θ, Continuous (β q χ θ)) (hS : ∀ q χ θ, Continuous (S q χ θ)) {c : ℝ}
    (hc : 0 < c) :
    2 * ‖fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, β q χ θ t * S q χ θ t)‖ ≤
      c * fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, ‖β q χ θ t‖ ^ 2) +
        fam Qs k (fun q χ θ ↦ ∫ t in dyadic T, ‖S q χ θ t‖ ^ 2) / c := by sorry
