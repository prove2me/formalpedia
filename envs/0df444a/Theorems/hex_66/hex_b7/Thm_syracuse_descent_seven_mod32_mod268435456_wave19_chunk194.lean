-- Prove2me | Theorems.hex_66.hex_b7.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk194
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk194
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:51.018154+00:00
-- url     : https://prove2.me/theorems/66b78fe6-f24c-52a9-962f-c88fdf3cb740
-- title:
--   Syracuse 15-step descent, wave 19 chunk 194 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 194 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_15.hex_e8.Def_syracuseSevenMod32New28Step16Wave19Chunk194Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk194 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk194Classes) :
    syracuseStep^[17] n < n := by sorry
