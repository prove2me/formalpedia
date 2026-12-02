-- Prove2me | Theorems.hex_94.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk157
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk157
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.696165+00:00
-- url     : https://prove2.me/theorems/945c6db9-0f13-51ed-8857-9fc8f53ed165
-- title:
--   Syracuse 15-step descent, wave 17 chunk 157 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 157 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7a.hex_ab.Def_syracuseSevenMod32New28Step16Wave17Chunk157Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk157 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk157Classes) :
    syracuseStep^[17] n < n := by sorry
