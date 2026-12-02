-- Prove2me | Theorems.hex_4f.hex_11.Thm_syracuse_descent_seven_mod32_mod268435456_wave2_chunk09
-- name    : syracuse_descent_seven_mod32_mod268435456_wave2_chunk09
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:50:07.608909+00:00
-- url     : https://prove2.me/theorems/4f11f9aa-738c-59ef-8113-e168e39e2c92
-- title:
--   Syracuse 15-step descent, wave 2 chunk 9 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 2 chunk 9 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_50.hex_d9.Def_syracuseSevenMod32New28Step14Wave2Chunk09Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave2_chunk09 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave2Chunk09Classes) :
    syracuseStep^[15] n < n := by sorry
