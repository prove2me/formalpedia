-- Prove2me | Theorems.hex_9c.hex_85.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk107
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk107
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.5118+00:00
-- url     : https://prove2.me/theorems/9c855599-81a6-54f0-93f8-943813b288d9
-- title:
--   Syracuse 15-step descent, wave 15 chunk 107 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 107 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e3.hex_0a.Def_syracuseSevenMod32New28Step16Wave15Chunk107Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk107 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk107Classes) :
    syracuseStep^[17] n < n := by sorry
