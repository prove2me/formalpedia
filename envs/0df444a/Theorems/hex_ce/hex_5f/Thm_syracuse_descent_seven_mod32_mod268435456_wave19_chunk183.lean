-- Prove2me | Theorems.hex_ce.hex_5f.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk183
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk183
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:49.713907+00:00
-- url     : https://prove2.me/theorems/ce5fdc50-d737-55a9-ac4a-b123cfb6ca0f
-- title:
--   Syracuse 15-step descent, wave 19 chunk 183 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 183 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_5f.Def_syracuseSevenMod32New28Step16Wave19Chunk183Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk183 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk183Classes) :
    syracuseStep^[17] n < n := by sorry
