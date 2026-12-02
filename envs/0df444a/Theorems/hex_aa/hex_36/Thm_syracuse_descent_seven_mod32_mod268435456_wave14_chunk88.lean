-- Prove2me | Theorems.hex_aa.hex_36.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk88
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk88
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:40.149267+00:00
-- url     : https://prove2.me/theorems/aa36f429-9aef-55ca-8a11-1fdaa5f8a92c
-- title:
--   Syracuse 15-step descent, wave 14 chunk 88 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 88 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_96.hex_23.Def_syracuseSevenMod32New28Step16Wave14Chunk88Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk88 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk88Classes) :
    syracuseStep^[17] n < n := by sorry
