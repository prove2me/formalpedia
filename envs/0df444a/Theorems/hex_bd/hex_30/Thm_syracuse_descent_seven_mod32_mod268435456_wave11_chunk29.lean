-- Prove2me | Theorems.hex_bd.hex_30.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk29
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk29
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:15.92222+00:00
-- url     : https://prove2.me/theorems/bd30d4be-0dbb-55e4-90e6-906b1d07df5f
-- title:
--   Syracuse 15-step descent, wave 11 chunk 29 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 29 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_65.hex_cc.Def_syracuseSevenMod32New28Step16Wave11Chunk29Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk29 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk29Classes) :
    syracuseStep^[17] n < n := by sorry
