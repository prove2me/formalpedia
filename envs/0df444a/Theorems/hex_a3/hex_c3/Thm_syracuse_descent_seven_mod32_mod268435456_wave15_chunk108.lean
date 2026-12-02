-- Prove2me | Theorems.hex_a3.hex_c3.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk108
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk108
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.562927+00:00
-- url     : https://prove2.me/theorems/a3c36095-7400-56db-90bb-c4a2e5ab3c7a
-- title:
--   Syracuse 15-step descent, wave 15 chunk 108 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 108 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bd.hex_5f.Def_syracuseSevenMod32New28Step16Wave15Chunk108Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk108 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk108Classes) :
    syracuseStep^[17] n < n := by sorry
