-- Prove2me | Theorems.hex_9a.hex_c0.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk154
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk154
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.668285+00:00
-- url     : https://prove2.me/theorems/9ac03874-8020-5679-8159-5dd82f909517
-- title:
--   Syracuse 15-step descent, wave 9 chunk 154 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 154 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_d9.Def_syracuseSevenMod32New28Step14Wave9Chunk154Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk154 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk154Classes) :
    syracuseStep^[15] n < n := by sorry
