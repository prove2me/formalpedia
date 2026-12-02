-- Prove2me | Theorems.hex_68.hex_ef.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk51
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk51
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:15.995893+00:00
-- url     : https://prove2.me/theorems/68efb05b-3296-5f94-a913-dc6fa7037127
-- title:
--   Syracuse 15-step descent, wave 4 chunk 51 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 51 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_60.hex_00.Def_syracuseSevenMod32New28Step14Wave4Chunk51Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk51 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk51Classes) :
    syracuseStep^[15] n < n := by sorry
