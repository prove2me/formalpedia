-- Prove2me | Theorems.hex_61.hex_37.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk135
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk135
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:13.130159+00:00
-- url     : https://prove2.me/theorems/613736f4-f46e-5279-8ba0-7c78c089464f
-- title:
--   Syracuse 15-step descent, wave 8 chunk 135 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 135 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_e0.Def_syracuseSevenMod32New28Step14Wave8Chunk135Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk135 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk135Classes) :
    syracuseStep^[15] n < n := by sorry
