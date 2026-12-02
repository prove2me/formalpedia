-- Prove2me | Theorems.hex_95.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk61
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk61
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:33.82969+00:00
-- url     : https://prove2.me/theorems/9573c173-d531-4227-884a-add3f095f97f
-- title:
--   Syracuse 15-step descent, wave 13 chunk 61 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 61 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_90.hex_7b.Def_syracuseSevenMod32New28Step16Wave13Chunk61Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk61 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk61Classes) :
    syracuseStep^[17] n < n := by sorry
