-- Prove2me | Theorems.hex_66.hex_29.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk116
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk116
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.625334+00:00
-- url     : https://prove2.me/theorems/66293169-9e2d-5cc9-a1c5-594148ff63ec
-- title:
--   Syracuse 15-step descent, wave 15 chunk 116 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 116 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_d4.Def_syracuseSevenMod32New28Step16Wave15Chunk116Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk116 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk116Classes) :
    syracuseStep^[17] n < n := by sorry
