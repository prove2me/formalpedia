-- Prove2me | Theorems.hex_80.hex_13.Thm_Young_Hybrid_trivial_bound_all
-- name    : Young.Hybrid.trivial_bound_all
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:09.068618+00:00
-- url     : https://prove2.me/theorems/801355e3-fe7e-51b6-aa94-061859027eea
-- title:
--   Young's trivial bound (1.5) for all characters
-- statement:
--   **Young's trivial bound (1.5)**: $\Delta (Q, k, T, N) \le  6200 (1 + log N)(1 + log T)(Q^2kT\sqrtN + N)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Trivial`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean#L246-L428

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}
open scoped Classical

theorem Young.Hybrid.trivial_bound_all {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hN : 1 ≤ N) (α : ℕ × ℕ → ℂ) :
    youngSumAll Q k T N α ≤
      (6200 * (1 + Real.log N) * (1 + Real.log T) * (Q ^ 2 * k * T * Real.sqrt N + N)) *
        ∑ p ∈ pairs N, ‖α p‖ ^ 2 := by sorry
