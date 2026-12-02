-- Prove2me | Theorems.hex_9b.hex_10.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk73
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk73
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:35.293322+00:00
-- url     : https://prove2.me/theorems/9b105eaa-c6f1-5cc1-938e-85b63317daf0
-- title:
--   Syracuse 15-step descent, wave 13 chunk 73 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 73 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_5d.Def_syracuseSevenMod32New28Step16Wave13Chunk73Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk73 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk73Classes) :
    syracuseStep^[17] n < n := by sorry
