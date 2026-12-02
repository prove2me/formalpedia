-- Prove2me | Theorems.hex_93.hex_eb.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1302
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1302
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:15.13881+00:00
-- url     : https://prove2.me/theorems/93ebaeff-63c8-59a6-8a00-20f7223d853b
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1302 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1302 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_c2.Def_syracuseSevenMod32New32Step18Wave101Chunk1302Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1302 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1302Classes) :
    syracuseStep^[19] n < n := by sorry
