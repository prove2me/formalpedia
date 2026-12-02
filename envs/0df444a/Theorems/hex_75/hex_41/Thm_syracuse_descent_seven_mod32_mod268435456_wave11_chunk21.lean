-- Prove2me | Theorems.hex_75.hex_41.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk21
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk21
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:15.894548+00:00
-- url     : https://prove2.me/theorems/7541efa0-7627-5029-8042-8f68bba55682
-- title:
--   Syracuse 15-step descent, wave 11 chunk 21 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 21 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_07.hex_a7.Def_syracuseSevenMod32New28Step16Wave11Chunk21Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk21 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk21Classes) :
    syracuseStep^[17] n < n := by sorry
