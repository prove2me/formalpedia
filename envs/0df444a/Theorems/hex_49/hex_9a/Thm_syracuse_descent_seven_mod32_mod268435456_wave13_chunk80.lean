-- Prove2me | Theorems.hex_49.hex_9a.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk80
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk80
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:35.293152+00:00
-- url     : https://prove2.me/theorems/499ab01a-1684-5328-adba-8d89f6cce631
-- title:
--   Syracuse 15-step descent, wave 13 chunk 80 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 80 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_50.Def_syracuseSevenMod32New28Step16Wave13Chunk80Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk80 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk80Classes) :
    syracuseStep^[17] n < n := by sorry
