-- Prove2me | Theorems.hex_d1.hex_b7.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk96
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk96
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:18.27515+00:00
-- url     : https://prove2.me/theorems/d1b772e8-815a-50fc-a3a4-3baa4a70d81b
-- title:
--   Syracuse 15-step descent, wave 6 chunk 96 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 96 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_2a.Def_syracuseSevenMod32New28Step14Wave6Chunk96Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk96 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk96Classes) :
    syracuseStep^[15] n < n := by sorry
