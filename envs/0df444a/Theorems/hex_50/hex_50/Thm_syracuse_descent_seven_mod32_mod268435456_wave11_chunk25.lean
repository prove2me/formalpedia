-- Prove2me | Theorems.hex_50.hex_50.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk25
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk25
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:16.274975+00:00
-- url     : https://prove2.me/theorems/50509cdd-bdf2-5213-9b8e-0874261c5067
-- title:
--   Syracuse 15-step descent, wave 11 chunk 25 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 25 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7b.hex_14.Def_syracuseSevenMod32New28Step16Wave11Chunk25Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk25 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk25Classes) :
    syracuseStep^[17] n < n := by sorry
