-- Prove2me | Theorems.hex_5a.hex_6a.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk79
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk79
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:09.647076+00:00
-- url     : https://prove2.me/theorems/5a6a8755-8d15-50af-a314-0b5132bf0598
-- title:
--   Syracuse 15-step descent, wave 5 chunk 79 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 79 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a8.hex_36.Def_syracuseSevenMod32New28Step14Wave5Chunk79Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk79 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk79Classes) :
    syracuseStep^[15] n < n := by sorry
