-- Prove2me | Theorems.hex_a7.hex_ee.Thm_Young_Hybrid_largeSieve_family_interval
-- name    : Young.Hybrid.largeSieve_family_interval
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:00.913852+00:00
-- url     : https://prove2.me/theorems/a7ee4f07-91d0-59fd-9fab-9112b1c17689
-- title:
--   Large sieve for the family on an interval
-- statement:
--   The large sieve for the family, for coefficients supported in $[M, M + L)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `HybridSieve`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean#L92-L135

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.largeSieve_family_interval (hQ : 1 ≤ Q) (hk : 1 ≤ k) (M L : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, M ≤ n ∧ n < M + L) (b : ℕ → ℂ) :
    famSum Q k (fun q χ θ ↦ ‖∑ n ∈ s, b n * χ n * θ n‖ ^ 2) ≤
      (4 * L + 5 * ((Q : ℝ) ^ 2 * k) + 4) * ∑ n ∈ s, ‖b n‖ ^ 2 := by sorry
