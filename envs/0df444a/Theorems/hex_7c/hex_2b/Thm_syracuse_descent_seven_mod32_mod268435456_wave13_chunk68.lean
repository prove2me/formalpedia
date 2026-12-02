-- Prove2me | Theorems.hex_7c.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk68
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk68
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:34.631122+00:00
-- url     : https://prove2.me/theorems/7c2b12ac-9d56-5a12-8060-124ebb820371
-- title:
--   Syracuse 15-step descent, wave 13 chunk 68 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 68 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_11.hex_93.Def_syracuseSevenMod32New28Step16Wave13Chunk68Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk68 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk68Classes) :
    syracuseStep^[17] n < n := by sorry
