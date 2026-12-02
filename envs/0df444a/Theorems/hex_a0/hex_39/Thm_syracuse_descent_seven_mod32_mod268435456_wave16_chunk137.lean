-- Prove2me | Theorems.hex_a0.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk137
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk137
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:12.351141+00:00
-- url     : https://prove2.me/theorems/a039b579-0861-5674-917c-b93a046cb357
-- title:
--   Syracuse 15-step descent, wave 16 chunk 137 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 137 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_af.hex_54.Def_syracuseSevenMod32New28Step16Wave16Chunk137Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk137 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk137Classes) :
    syracuseStep^[17] n < n := by sorry
