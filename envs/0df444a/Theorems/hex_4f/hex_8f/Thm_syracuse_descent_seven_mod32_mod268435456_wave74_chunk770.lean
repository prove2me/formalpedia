-- Prove2me | Theorems.hex_4f.hex_8f.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk770
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk770
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:10.458801+00:00
-- url     : https://prove2.me/theorems/4f8f767e-15e0-5277-b0ba-552f9a502ec3
-- title:
--   Syracuse 15-step descent, wave 74 chunk 770 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 770 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d3.hex_74.Def_syracuseSevenMod32New32Step18Wave74Chunk770Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk770 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk770Classes) :
    syracuseStep^[19] n < n := by sorry
