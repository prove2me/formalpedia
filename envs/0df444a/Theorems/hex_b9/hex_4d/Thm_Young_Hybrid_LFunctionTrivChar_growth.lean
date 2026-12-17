-- Prove2me | Theorems.hex_b9.hex_4d.Thm_Young_Hybrid_LFunctionTrivChar_growth
-- name    : Young.Hybrid.LFunctionTrivChar_growth
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:34.732761+00:00
-- url     : https://prove2.me/theorems/b94da16b-1f07-5d80-a834-56ed31aa78a7
-- title:
--   Growth of the trivial-character L-function
-- statement:
--   **Growth of the trivial-character $L$-function** mod $N$ on $Re s \ge  -1/2$, $s \ne  1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `LFunGrowth`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/LFunGrowth.lean#L508-L535

import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

theorem Young.Hybrid.LFunctionTrivChar_growth (N : ℕ) [NeZero N] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s ≠ 1 →
      ‖DirichletCharacter.LFunctionTrivChar N s‖ ≤ C * ((1 + ‖s‖) ^ 2 + ‖s - 1‖⁻¹) := by sorry
