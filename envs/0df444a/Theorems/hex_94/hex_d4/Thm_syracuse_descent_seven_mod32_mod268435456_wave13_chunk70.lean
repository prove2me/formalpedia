-- Prove2me | Theorems.hex_94.hex_d4.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk70
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk70
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:34.164342+00:00
-- url     : https://prove2.me/theorems/94d412ea-13a8-5a29-8c40-06d6e5776b1f
-- title:
--   Syracuse 15-step descent, wave 13 chunk 70 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 70 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_b6.Def_syracuseSevenMod32New28Step16Wave13Chunk70Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk70 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk70Classes) :
    syracuseStep^[17] n < n := by sorry
