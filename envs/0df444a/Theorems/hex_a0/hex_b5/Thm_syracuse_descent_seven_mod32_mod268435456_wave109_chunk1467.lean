-- Prove2me | Theorems.hex_a0.hex_b5.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1467
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1467
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:39.866514+00:00
-- url     : https://prove2.me/theorems/a0b55477-2289-5a8c-9cb9-4d07dd8d6e45
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1467 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1467 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0e.hex_e3.Def_syracuseSevenMod32New32Step18Wave109Chunk1467Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1467 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1467Classes) :
    syracuseStep^[19] n < n := by sorry
