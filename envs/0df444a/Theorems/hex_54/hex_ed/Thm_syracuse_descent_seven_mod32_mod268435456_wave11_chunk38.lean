-- Prove2me | Theorems.hex_54.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk38
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk38
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:17.357911+00:00
-- url     : https://prove2.me/theorems/54ed5d4f-e78e-5573-a084-159c953fdeee
-- title:
--   Syracuse 15-step descent, wave 11 chunk 38 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 38 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fe.hex_d4.Def_syracuseSevenMod32New28Step16Wave11Chunk38Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk38 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk38Classes) :
    syracuseStep^[17] n < n := by sorry
