-- Prove2me | Theorems.hex_6f.hex_10.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1059
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1059
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:14.085159+00:00
-- url     : https://prove2.me/theorems/6f10ba2c-4b04-5057-815c-c837b5207b9c
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1059 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1059 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_42.Def_syracuseSevenMod32New32Step18Wave88Chunk1059Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1059 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1059Classes) :
    syracuseStep^[19] n < n := by sorry
