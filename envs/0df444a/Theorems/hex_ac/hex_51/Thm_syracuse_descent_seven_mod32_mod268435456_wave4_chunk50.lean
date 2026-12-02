-- Prove2me | Theorems.hex_ac.hex_51.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk50
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk50
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:16.109011+00:00
-- url     : https://prove2.me/theorems/ac5138aa-3342-579d-a113-969eab523c3c
-- title:
--   Syracuse 15-step descent, wave 4 chunk 50 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 50 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_52.hex_c8.Def_syracuseSevenMod32New28Step14Wave4Chunk50Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk50 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk50Classes) :
    syracuseStep^[15] n < n := by sorry
