-- Prove2me | Theorems.hex_7c.hex_48.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk128
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk128
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:11.662938+00:00
-- url     : https://prove2.me/theorems/7c488589-f6ba-5663-aa93-2cfdf11029fc
-- title:
--   Syracuse 15-step descent, wave 16 chunk 128 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 128 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2a.hex_93.Def_syracuseSevenMod32New28Step16Wave16Chunk128Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk128 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk128Classes) :
    syracuseStep^[17] n < n := by sorry
