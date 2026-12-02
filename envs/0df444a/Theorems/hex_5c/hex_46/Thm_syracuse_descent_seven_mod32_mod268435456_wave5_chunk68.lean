-- Prove2me | Theorems.hex_5c.hex_46.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk68
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk68
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:09.053569+00:00
-- url     : https://prove2.me/theorems/5c460c66-a8c2-558e-b4ae-2c327887794f
-- title:
--   Syracuse 15-step descent, wave 5 chunk 68 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 68 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6d.hex_a8.Def_syracuseSevenMod32New28Step14Wave5Chunk68Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk68 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk68Classes) :
    syracuseStep^[15] n < n := by sorry
