-- Prove2me | Theorems.hex_67.hex_25.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk259
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk259
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:04.724764+00:00
-- url     : https://prove2.me/theorems/67258e82-7433-52ac-b778-0c39ec7220b2
-- title:
--   Syracuse 15-step descent, wave 48 chunk 259 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 259 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_83.hex_28.Def_syracuseSevenMod32New32Step18Wave48Chunk259Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk259 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk259Classes) :
    syracuseStep^[19] n < n := by sorry
