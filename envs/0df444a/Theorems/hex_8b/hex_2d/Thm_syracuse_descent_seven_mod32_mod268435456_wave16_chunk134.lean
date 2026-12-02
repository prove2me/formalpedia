-- Prove2me | Theorems.hex_8b.hex_2d.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk134
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk134
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:11.924472+00:00
-- url     : https://prove2.me/theorems/8b2d754a-ea83-5003-8296-cf9702809a11
-- title:
--   Syracuse 15-step descent, wave 16 chunk 134 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 134 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_64.hex_30.Def_syracuseSevenMod32New28Step16Wave16Chunk134Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk134 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk134Classes) :
    syracuseStep^[17] n < n := by sorry
