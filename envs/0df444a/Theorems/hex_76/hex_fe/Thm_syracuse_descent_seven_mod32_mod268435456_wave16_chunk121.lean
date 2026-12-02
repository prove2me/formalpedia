-- Prove2me | Theorems.hex_76.hex_fe.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk121
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk121
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:10.634019+00:00
-- url     : https://prove2.me/theorems/76fedc36-daf4-55b8-b53d-3780051f39b8
-- title:
--   Syracuse 15-step descent, wave 16 chunk 121 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 121 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_04.hex_4e.Def_syracuseSevenMod32New28Step16Wave16Chunk121Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk121 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk121Classes) :
    syracuseStep^[17] n < n := by sorry
