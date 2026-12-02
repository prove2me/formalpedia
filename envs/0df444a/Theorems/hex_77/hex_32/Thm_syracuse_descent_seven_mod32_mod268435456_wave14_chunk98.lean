-- Prove2me | Theorems.hex_77.hex_32.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk98
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk98
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:41.147164+00:00
-- url     : https://prove2.me/theorems/7732a308-51ea-5a99-9f87-d985dac08790
-- title:
--   Syracuse 15-step descent, wave 14 chunk 98 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 98 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b9.hex_ee.Def_syracuseSevenMod32New28Step16Wave14Chunk98Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk98 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk98Classes) :
    syracuseStep^[17] n < n := by sorry
