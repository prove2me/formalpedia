-- Prove2me | Theorems.hex_a5.hex_d1.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk184
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk184
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:49.722738+00:00
-- url     : https://prove2.me/theorems/a5d14023-2f84-5016-87e7-3d0a4506586c
-- title:
--   Syracuse 15-step descent, wave 19 chunk 184 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 184 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_6e.Def_syracuseSevenMod32New28Step16Wave19Chunk184Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk184 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk184Classes) :
    syracuseStep^[17] n < n := by sorry
