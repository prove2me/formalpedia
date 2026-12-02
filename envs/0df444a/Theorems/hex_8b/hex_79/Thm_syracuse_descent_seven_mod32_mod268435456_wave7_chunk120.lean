-- Prove2me | Theorems.hex_8b.hex_79.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk120
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk120
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:38.851071+00:00
-- url     : https://prove2.me/theorems/8b79fa79-22ff-5ec4-aa8a-47ed1f9829ed
-- title:
--   Syracuse 15-step descent, wave 7 chunk 120 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 120 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_81.hex_e8.Def_syracuseSevenMod32New28Step14Wave7Chunk120Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk120 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk120Classes) :
    syracuseStep^[15] n < n := by sorry
