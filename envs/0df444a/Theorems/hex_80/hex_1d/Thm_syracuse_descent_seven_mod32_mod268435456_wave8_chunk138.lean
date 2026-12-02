-- Prove2me | Theorems.hex_80.hex_1d.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk138
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk138
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:11.977363+00:00
-- url     : https://prove2.me/theorems/801d3b51-47d1-5480-b782-b7b48ccb83cf
-- title:
--   Syracuse 15-step descent, wave 8 chunk 138 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 138 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4d.hex_5d.Def_syracuseSevenMod32New28Step14Wave8Chunk138Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk138 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk138Classes) :
    syracuseStep^[15] n < n := by sorry
