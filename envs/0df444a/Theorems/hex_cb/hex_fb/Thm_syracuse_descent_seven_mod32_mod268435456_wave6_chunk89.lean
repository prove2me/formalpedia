-- Prove2me | Theorems.hex_cb.hex_fb.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk89
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk89
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:16.866888+00:00
-- url     : https://prove2.me/theorems/cbfbd3dd-eb19-5645-aea5-84d210e9df31
-- title:
--   Syracuse 15-step descent, wave 6 chunk 89 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 89 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_c8.Def_syracuseSevenMod32New28Step14Wave6Chunk89Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk89 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk89Classes) :
    syracuseStep^[15] n < n := by sorry
