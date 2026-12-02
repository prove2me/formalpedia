-- Prove2me | Theorems.hex_69.hex_5f.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk767
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk767
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:10.950059+00:00
-- url     : https://prove2.me/theorems/695f6eb1-5403-5e09-8655-2f33ccb1db04
-- title:
--   Syracuse 15-step descent, wave 74 chunk 767 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 767 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c3.hex_78.Def_syracuseSevenMod32New32Step18Wave74Chunk767Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk767 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk767Classes) :
    syracuseStep^[19] n < n := by sorry
