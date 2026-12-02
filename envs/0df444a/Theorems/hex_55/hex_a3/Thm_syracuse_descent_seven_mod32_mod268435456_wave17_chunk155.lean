-- Prove2me | Theorems.hex_55.hex_a3.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk155
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk155
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.745459+00:00
-- url     : https://prove2.me/theorems/55a34310-0fb6-5c95-b873-8399dc836915
-- title:
--   Syracuse 15-step descent, wave 17 chunk 155 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 155 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7e.hex_55.Def_syracuseSevenMod32New28Step16Wave17Chunk155Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk155 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk155Classes) :
    syracuseStep^[17] n < n := by sorry
