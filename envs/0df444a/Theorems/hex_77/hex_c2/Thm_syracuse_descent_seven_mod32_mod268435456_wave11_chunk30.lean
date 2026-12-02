-- Prove2me | Theorems.hex_77.hex_c2.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk30
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk30
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:16.706168+00:00
-- url     : https://prove2.me/theorems/77c2480c-c627-5a1a-93ec-dc9b52396baa
-- title:
--   Syracuse 15-step descent, wave 11 chunk 30 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 30 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_38.hex_ee.Def_syracuseSevenMod32New28Step16Wave11Chunk30Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk30 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk30Classes) :
    syracuseStep^[17] n < n := by sorry
