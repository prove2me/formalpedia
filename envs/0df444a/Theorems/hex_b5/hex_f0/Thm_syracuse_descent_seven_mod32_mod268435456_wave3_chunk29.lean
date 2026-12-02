-- Prove2me | Theorems.hex_b5.hex_f0.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk29
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk29
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:41.45406+00:00
-- url     : https://prove2.me/theorems/b5f056c5-99e4-5ca2-998d-affdad2b2dcd
-- title:
--   Syracuse 15-step descent, wave 3 chunk 29 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 29 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_40.hex_8c.Def_syracuseSevenMod32New28Step14Wave3Chunk29Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk29 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk29Classes) :
    syracuseStep^[15] n < n := by sorry
