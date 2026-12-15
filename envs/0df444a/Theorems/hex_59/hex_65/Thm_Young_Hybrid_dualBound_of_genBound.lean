-- Prove2me | Theorems.hex_59.hex_65.Thm_Young_Hybrid_dualBound_of_genBound
-- name    : Young.Hybrid.dualBound_of_genBound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:59.178928+00:00
-- url     : https://prove2.me/theorems/59651481-c1d6-53e6-859d-64b9c381a5a9
-- title:
--   Duality: the primal bound implies the dual bound
-- statement:
--   **Duality, primal ⇒ dual.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Duality`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Duality.lean#L236-L259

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

theorem Young.Hybrid.dualBound_of_genBound (hΛ : ∀ q χ θ x, Continuous fun t ↦ Λ q χ θ t x) (hD : 0 ≤ D)
    (h : GenBound Qs k T N Λ D) : DualBound Qs k T N Λ D := by sorry
