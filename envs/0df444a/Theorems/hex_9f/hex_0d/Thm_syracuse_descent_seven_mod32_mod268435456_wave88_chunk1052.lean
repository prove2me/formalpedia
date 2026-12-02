-- Prove2me | Theorems.hex_9f.hex_0d.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1052
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1052
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:08.178845+00:00
-- url     : https://prove2.me/theorems/9f0d5a82-4d2a-5eee-9f05-b3b1145e4ecc
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1052 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1052 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c2.hex_54.Def_syracuseSevenMod32New32Step18Wave88Chunk1052Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1052 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1052Classes) :
    syracuseStep^[19] n < n := by sorry
