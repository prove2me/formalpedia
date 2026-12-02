-- Prove2me | Theorems.hex_c9.hex_ba.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk145
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk145
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.175328+00:00
-- url     : https://prove2.me/theorems/c9ba2a34-effc-59fd-8b97-e35d0778288a
-- title:
--   Syracuse 15-step descent, wave 17 chunk 145 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 145 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_69.hex_97.Def_syracuseSevenMod32New28Step16Wave17Chunk145Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk145 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk145Classes) :
    syracuseStep^[17] n < n := by sorry
