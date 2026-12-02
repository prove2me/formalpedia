-- Prove2me | Theorems.hex_c6.hex_ae.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk182
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk182
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:49.809268+00:00
-- url     : https://prove2.me/theorems/c6ae6cd9-fe6e-5122-9347-34b98e4ad2c5
-- title:
--   Syracuse 15-step descent, wave 19 chunk 182 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 182 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_09.hex_e7.Def_syracuseSevenMod32New28Step16Wave19Chunk182Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk182 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk182Classes) :
    syracuseStep^[17] n < n := by sorry
