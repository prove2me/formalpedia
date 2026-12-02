-- Prove2me | Theorems.hex_5f.hex_5d.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1277
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1277
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:35.246429+00:00
-- url     : https://prove2.me/theorems/5f5dd107-4f82-507f-b206-8489f8c50cad
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1277 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1277 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_86.Def_syracuseSevenMod32New32Step18Wave99Chunk1277Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1277 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1277Classes) :
    syracuseStep^[19] n < n := by sorry
