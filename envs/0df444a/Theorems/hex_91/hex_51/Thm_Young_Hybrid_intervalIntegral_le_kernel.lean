-- Prove2me | Theorems.hex_91.hex_51.Thm_Young_Hybrid_intervalIntegral_le_kernel
-- name    : Young.Hybrid.intervalIntegral_le_kernel
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:01.994026+00:00
-- url     : https://prove2.me/theorems/9151f896-7230-554b-b078-b352371b4713
-- title:
--   Lower bound for the Gaussian kernel on |t| <= T
-- statement:
--   On $|t| \le  T \le  T'/2$ the kernel $e^{-\pi  t^2/T'^2}$ is at least $1/3$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `HybridSieve`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/HybridSieve.lean#L289-L319

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Mathlib

open Finset ElliottHalberstam MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.intervalIntegral_le_kernel {T T' : ℝ} (hT : 0 ≤ T) (hTT : 2 * T ≤ T') (hT' : 0 < T')
    (f : ℝ → ℂ) (hf : Continuous f)
    (hint : Integrable (fun t : ℝ ↦ Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) * ‖f t‖ ^ 2)) :
    ∫ t in -T..T, ‖f t‖ ^ 2 ≤
      3 * ∫ t : ℝ, Real.exp (-(Real.pi / T' ^ 2) * t ^ 2) * ‖f t‖ ^ 2 := by sorry
