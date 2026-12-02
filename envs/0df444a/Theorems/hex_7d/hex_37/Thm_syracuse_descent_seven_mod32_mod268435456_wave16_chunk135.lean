-- Prove2me | Theorems.hex_7d.hex_37.Thm_syracuse_descent_seven_mod32_mod268435456_wave16_chunk135
-- name    : syracuse_descent_seven_mod32_mod268435456_wave16_chunk135
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:57:12.373395+00:00
-- url     : https://prove2.me/theorems/7d374518-c210-56f8-b6d6-3493bb41c08d
-- title:
--   Syracuse 15-step descent, wave 16 chunk 135 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 16 chunk 135 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a5.hex_20.Def_syracuseSevenMod32New28Step16Wave16Chunk135Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave16_chunk135 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave16Chunk135Classes) :
    syracuseStep^[17] n < n := by sorry
