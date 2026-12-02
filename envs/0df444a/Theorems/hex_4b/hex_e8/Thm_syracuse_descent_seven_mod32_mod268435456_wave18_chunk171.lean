-- Prove2me | Theorems.hex_4b.hex_e8.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk171
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk171
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:11.104404+00:00
-- url     : https://prove2.me/theorems/4be8522d-8add-51e0-a1c7-c046a7771f35
-- title:
--   Syracuse 15-step descent, wave 18 chunk 171 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 171 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cc.hex_1a.Def_syracuseSevenMod32New28Step16Wave18Chunk171Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk171 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk171Classes) :
    syracuseStep^[17] n < n := by sorry
