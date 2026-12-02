-- Prove2me | Theorems.hex_cc.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk122
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk122
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:11.099749+00:00
-- url     : https://prove2.me/theorems/cc7ace8d-a491-550c-bcbc-4f4f231a7116
-- title:
--   Syracuse 15-step descent, wave 8 chunk 122 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 122 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1d.hex_ba.Def_syracuseSevenMod32New28Step14Wave8Chunk122Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk122 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk122Classes) :
    syracuseStep^[15] n < n := by sorry
