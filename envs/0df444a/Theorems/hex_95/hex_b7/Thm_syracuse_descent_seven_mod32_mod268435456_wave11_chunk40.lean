-- Prove2me | Theorems.hex_95.hex_b7.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk40
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk40
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:17.237704+00:00
-- url     : https://prove2.me/theorems/95b703b1-1093-534c-a619-e20c0f5d3a6b
-- title:
--   Syracuse 15-step descent, wave 11 chunk 40 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 40 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_ca.Def_syracuseSevenMod32New28Step16Wave11Chunk40Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk40 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk40Classes) :
    syracuseStep^[17] n < n := by sorry
