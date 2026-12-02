-- Prove2me | Theorems.hex_99.hex_fd.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk113
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk113
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.993155+00:00
-- url     : https://prove2.me/theorems/99fd3aef-f7b4-515e-a780-24f92ebd15c8
-- title:
--   Syracuse 15-step descent, wave 15 chunk 113 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 113 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_79.hex_67.Def_syracuseSevenMod32New28Step16Wave15Chunk113Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk113 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk113Classes) :
    syracuseStep^[17] n < n := by sorry
