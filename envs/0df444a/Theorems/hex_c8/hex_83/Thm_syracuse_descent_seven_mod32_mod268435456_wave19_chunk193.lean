-- Prove2me | Theorems.hex_c8.hex_83.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk193
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk193
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:50.835216+00:00
-- url     : https://prove2.me/theorems/c883e2f7-86a8-5377-a3a8-6fb94f44647b
-- title:
--   Syracuse 15-step descent, wave 19 chunk 193 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 193 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_02.hex_50.Def_syracuseSevenMod32New28Step16Wave19Chunk193Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk193 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk193Classes) :
    syracuseStep^[17] n < n := by sorry
