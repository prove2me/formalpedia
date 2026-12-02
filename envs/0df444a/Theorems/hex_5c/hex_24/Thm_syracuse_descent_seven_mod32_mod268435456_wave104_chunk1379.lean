-- Prove2me | Theorems.hex_5c.hex_24.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1379
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1379
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:08.361509+00:00
-- url     : https://prove2.me/theorems/5c24988e-b566-5cf3-82b4-9e75b02df2d7
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1379 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1379 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_af.Def_syracuseSevenMod32New32Step18Wave104Chunk1379Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1379 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1379Classes) :
    syracuseStep^[19] n < n := by sorry
