-- Prove2me | Theorems.hex_87.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk76
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk76
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:09.903138+00:00
-- url     : https://prove2.me/theorems/874b929a-db6b-5dc0-94da-f5dac23519f8
-- title:
--   Syracuse 15-step descent, wave 5 chunk 76 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 76 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a0.hex_5a.Def_syracuseSevenMod32New28Step14Wave5Chunk76Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk76 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk76Classes) :
    syracuseStep^[15] n < n := by sorry
