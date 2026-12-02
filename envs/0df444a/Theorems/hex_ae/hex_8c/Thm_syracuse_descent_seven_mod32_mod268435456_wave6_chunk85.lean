-- Prove2me | Theorems.hex_ae.hex_8c.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk85
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk85
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:16.814151+00:00
-- url     : https://prove2.me/theorems/ae8cf903-6b12-5456-ac97-4d34e9e8250d
-- title:
--   Syracuse 15-step descent, wave 6 chunk 85 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 85 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1a.hex_bb.Def_syracuseSevenMod32New28Step14Wave6Chunk85Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk85 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk85Classes) :
    syracuseStep^[15] n < n := by sorry
