-- Prove2me | Theorems.hex_8a.hex_9b.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk95
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk95
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:17.265974+00:00
-- url     : https://prove2.me/theorems/8a9bd12c-5593-59d7-96d0-61d56bb329cf
-- title:
--   Syracuse 15-step descent, wave 6 chunk 95 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 95 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b2.hex_34.Def_syracuseSevenMod32New28Step14Wave6Chunk95Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk95 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk95Classes) :
    syracuseStep^[15] n < n := by sorry
