-- Prove2me | Theorems.hex_a7.hex_83.Thm_Young_Hybrid_hybrid_aux
-- name    : Young.Hybrid.hybrid_aux
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:01.429091+00:00
-- url     : https://prove2.me/theorems/a7834b68-b443-5e87-9820-40b36975e72c
-- title:
--   Hybrid large sieve with free parameters
-- statement:
--   The hybrid large sieve with free parameters $T' \ge  2T$ (kernel width) and $h \ge  0$ (near/far cut).
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `HybridSieve`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean#L321-L406

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.hybrid_aux (hQ : 1 ≤ Q) (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℂ) {T T' h : ℝ} (hT : 0 ≤ T)
    (hTT : 2 * T ≤ T') (hT' : 0 < T') (hh : 0 ≤ h) :
    famSum Q k (fun q χ θ ↦ ∫ t in -T..T,
        ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      3 * T' * (2 * (4 * (N * (Real.exp (2 * h) - 1) + 1) + 5 * ((Q : ℝ) ^ 2 * k) + 4) +
        Real.sqrt 2 * (2 * (4 * N + 5 * ((Q : ℝ) ^ 2 * k) + 4)) *
          Real.exp (-(T' ^ 2 / (2 * Real.pi)) * h ^ 2)) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by sorry
