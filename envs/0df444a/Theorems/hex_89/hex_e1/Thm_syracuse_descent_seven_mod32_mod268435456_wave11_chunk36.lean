-- Prove2me | Theorems.hex_89.hex_e1.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk36
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk36
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:16.935843+00:00
-- url     : https://prove2.me/theorems/89e133cc-d8d0-50f0-bc8d-bcc2f5a8412f
-- title:
--   Syracuse 15-step descent, wave 11 chunk 36 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 36 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cc.hex_63.Def_syracuseSevenMod32New28Step16Wave11Chunk36Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk36 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk36Classes) :
    syracuseStep^[17] n < n := by sorry
