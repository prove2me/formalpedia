-- Prove2me | Theorems.hex_b0.hex_6a.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk39
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk39
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:42.698213+00:00
-- url     : https://prove2.me/theorems/b06aeb7f-45d9-5cd4-bf36-54229f8cdffa
-- title:
--   Syracuse 15-step descent, wave 3 chunk 39 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 39 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f4.hex_db.Def_syracuseSevenMod32New28Step14Wave3Chunk39Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk39 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk39Classes) :
    syracuseStep^[15] n < n := by sorry
