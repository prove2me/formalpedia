-- Prove2me | Theorems.hex_78.hex_b0.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk94
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk94
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:40.943758+00:00
-- url     : https://prove2.me/theorems/78b04398-268d-5534-8bf2-c77651a57c20
-- title:
--   Syracuse 15-step descent, wave 14 chunk 94 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 94 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_b4.Def_syracuseSevenMod32New28Step16Wave14Chunk94Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk94 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk94Classes) :
    syracuseStep^[17] n < n := by sorry
