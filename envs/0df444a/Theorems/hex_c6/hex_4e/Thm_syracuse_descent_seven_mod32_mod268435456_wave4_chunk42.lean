-- Prove2me | Theorems.hex_c6.hex_4e.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk42
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk42
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:14.305187+00:00
-- url     : https://prove2.me/theorems/c64e5cf9-8976-5088-bd1f-d9e047a8677c
-- title:
--   Syracuse 15-step descent, wave 4 chunk 42 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 42 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_ab.Def_syracuseSevenMod32New28Step14Wave4Chunk42Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk42 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk42Classes) :
    syracuseStep^[15] n < n := by sorry
