-- Prove2me | Theorems.hex_73.hex_12.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk100
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk100
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:40.852673+00:00
-- url     : https://prove2.me/theorems/7312898e-56fc-5c35-9e1a-a5970a501fc7
-- title:
--   Syracuse 15-step descent, wave 14 chunk 100 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 100 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_73.hex_1e.Def_syracuseSevenMod32New28Step16Wave14Chunk100Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk100 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk100Classes) :
    syracuseStep^[17] n < n := by sorry
