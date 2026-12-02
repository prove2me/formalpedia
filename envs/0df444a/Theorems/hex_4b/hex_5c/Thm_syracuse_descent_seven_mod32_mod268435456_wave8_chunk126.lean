-- Prove2me | Theorems.hex_4b.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk126
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk126
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:11.168975+00:00
-- url     : https://prove2.me/theorems/4b5c11bf-bf55-51ef-a8b0-fcac88ae206e
-- title:
--   Syracuse 15-step descent, wave 8 chunk 126 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 126 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a2.hex_33.Def_syracuseSevenMod32New28Step14Wave8Chunk126Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk126 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk126Classes) :
    syracuseStep^[15] n < n := by sorry
