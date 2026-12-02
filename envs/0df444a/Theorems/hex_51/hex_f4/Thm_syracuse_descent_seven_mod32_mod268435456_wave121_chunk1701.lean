-- Prove2me | Theorems.hex_51.hex_f4.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1701
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1701
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:42.514181+00:00
-- url     : https://prove2.me/theorems/51f46443-7c01-563c-ace7-2c0b14e4aa99
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1701 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1701 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_38.hex_00.Def_syracuseSevenMod32New32Step18Wave121Chunk1701Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1701 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1701Classes) :
    syracuseStep^[19] n < n := by sorry
