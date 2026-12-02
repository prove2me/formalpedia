-- Prove2me | Theorems.hex_c2.hex_40.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk69
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk69
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:34.618897+00:00
-- url     : https://prove2.me/theorems/c240f0fc-5bb1-5df3-9b26-931531faca97
-- title:
--   Syracuse 15-step descent, wave 13 chunk 69 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 69 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d5.hex_68.Def_syracuseSevenMod32New28Step16Wave13Chunk69Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk69 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk69Classes) :
    syracuseStep^[17] n < n := by sorry
