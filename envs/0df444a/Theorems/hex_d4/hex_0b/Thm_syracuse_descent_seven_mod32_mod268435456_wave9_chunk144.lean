-- Prove2me | Theorems.hex_d4.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk144
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk144
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:42.199969+00:00
-- url     : https://prove2.me/theorems/d40bd343-c160-5e85-b4b2-4fd0a937743d
-- title:
--   Syracuse 15-step descent, wave 9 chunk 144 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 144 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_54.hex_ff.Def_syracuseSevenMod32New28Step14Wave9Chunk144Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk144 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk144Classes) :
    syracuseStep^[15] n < n := by sorry
