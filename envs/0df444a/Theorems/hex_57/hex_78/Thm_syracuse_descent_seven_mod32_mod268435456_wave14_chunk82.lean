-- Prove2me | Theorems.hex_57.hex_78.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk82
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk82
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:39.552864+00:00
-- url     : https://prove2.me/theorems/5778b9c2-8bfc-59e4-9896-6c2b502faa71
-- title:
--   Syracuse 15-step descent, wave 14 chunk 82 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 82 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c4.hex_63.Def_syracuseSevenMod32New28Step16Wave14Chunk82Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk82 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk82Classes) :
    syracuseStep^[17] n < n := by sorry
