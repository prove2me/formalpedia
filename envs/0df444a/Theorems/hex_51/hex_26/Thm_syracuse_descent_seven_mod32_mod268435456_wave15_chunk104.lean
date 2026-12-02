-- Prove2me | Theorems.hex_51.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk104
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk104
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.194223+00:00
-- url     : https://prove2.me/theorems/51260502-9261-5f64-8e93-80e1f4b36094
-- title:
--   Syracuse 15-step descent, wave 15 chunk 104 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 104 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d9.hex_d7.Def_syracuseSevenMod32New28Step16Wave15Chunk104Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk104 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk104Classes) :
    syracuseStep^[17] n < n := by sorry
