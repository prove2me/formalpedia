-- Prove2me | Theorems.hex_8b.hex_fa.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk23
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk23
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:15.53218+00:00
-- url     : https://prove2.me/theorems/8bfadc7f-a535-5af2-81c0-c4eb22bfdc31
-- title:
--   Syracuse 15-step descent, wave 11 chunk 23 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 23 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ef.hex_19.Def_syracuseSevenMod32New28Step16Wave11Chunk23Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk23 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk23Classes) :
    syracuseStep^[17] n < n := by sorry
