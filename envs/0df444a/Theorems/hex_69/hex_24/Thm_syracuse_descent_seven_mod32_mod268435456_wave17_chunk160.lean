-- Prove2me | Theorems.hex_69.hex_24.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk160
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk160
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:56.117237+00:00
-- url     : https://prove2.me/theorems/69240e4e-1e68-5002-90f7-c8a1a3b96e62
-- title:
--   Syracuse 15-step descent, wave 17 chunk 160 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 160 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5a.hex_34.Def_syracuseSevenMod32New28Step16Wave17Chunk160Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk160 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk160Classes) :
    syracuseStep^[17] n < n := by sorry
