-- Prove2me | Theorems.hex_53.hex_e7.Thm_Young_Hybrid_genBound_of_dualBound
-- name    : Young.Hybrid.genBound_of_dualBound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.579674+00:00
-- url     : https://prove2.me/theorems/53e7dcee-0a7f-5ab5-bfd1-9b7240489492
-- title:
--   Duality: the dual bound implies the primal bound
-- statement:
--   **Duality, dual ⇒ primal.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Duality`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Duality.lean#L261-L295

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
variable {Qs : Finset ℕ} {T N D : ℝ} {Λ : Kern k}

theorem Young.Hybrid.genBound_of_dualBound (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (hD : 0 ≤ D)
    (h : DualBound Qs k T N Λ D) : GenBound Qs k T N Λ D := by sorry
