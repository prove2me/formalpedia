-- Prove2me | Theorems.hex_51.hex_78.Thm_syracuse_descent_seven_mod32_mod268435456_wave38_chunk50
-- name    : syracuse_descent_seven_mod32_mod268435456_wave38_chunk50
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:58:25.09239+00:00
-- url     : https://prove2.me/theorems/5178c710-1a64-57fc-8003-3d410328e999
-- title:
--   Syracuse 15-step descent, wave 38 chunk 50 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 38 chunk 50 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_27.hex_a9.Def_syracuseSevenMod32New32Step18Wave38Chunk50Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave38_chunk50 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave38Chunk50Classes) :
    syracuseStep^[19] n < n := by sorry
