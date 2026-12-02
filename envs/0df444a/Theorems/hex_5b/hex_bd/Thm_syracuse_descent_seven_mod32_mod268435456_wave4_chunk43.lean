-- Prove2me | Theorems.hex_5b.hex_bd.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk43
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk43
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:14.490638+00:00
-- url     : https://prove2.me/theorems/5bbdbc7c-dbea-510c-8794-7681e0c98897
-- title:
--   Syracuse 15-step descent, wave 4 chunk 43 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 43 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_4d.Def_syracuseSevenMod32New28Step14Wave4Chunk43Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk43 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk43Classes) :
    syracuseStep^[15] n < n := by sorry
