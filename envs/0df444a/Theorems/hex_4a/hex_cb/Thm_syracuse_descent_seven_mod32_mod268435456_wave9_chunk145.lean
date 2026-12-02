-- Prove2me | Theorems.hex_4a.hex_cb.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk145
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk145
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.000971+00:00
-- url     : https://prove2.me/theorems/4acbd565-c687-5ebd-bff7-f157c980eda6
-- title:
--   Syracuse 15-step descent, wave 9 chunk 145 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 145 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_10.hex_95.Def_syracuseSevenMod32New28Step14Wave9Chunk145Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk145 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk145Classes) :
    syracuseStep^[15] n < n := by sorry
