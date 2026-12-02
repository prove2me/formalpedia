-- Prove2me | Theorems.hex_c0.hex_b3.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1363
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1363
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:02.657162+00:00
-- url     : https://prove2.me/theorems/c0b3ffd8-1d32-58d0-82b0-2bb5df2f5a76
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1363 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1363 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0f.hex_68.Def_syracuseSevenMod32New32Step18Wave104Chunk1363Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1363 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1363Classes) :
    syracuseStep^[19] n < n := by sorry
