-- Prove2me | Theorems.hex_a1.hex_14.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk53
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk53
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:15.65658+00:00
-- url     : https://prove2.me/theorems/a1145aa4-4852-57c6-bee3-683b0653cde7
-- title:
--   Syracuse 15-step descent, wave 4 chunk 53 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 53 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_11.hex_d9.Def_syracuseSevenMod32New28Step14Wave4Chunk53Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk53 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk53Classes) :
    syracuseStep^[15] n < n := by sorry
