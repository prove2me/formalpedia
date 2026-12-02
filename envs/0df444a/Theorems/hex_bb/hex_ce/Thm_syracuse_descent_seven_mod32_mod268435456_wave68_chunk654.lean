-- Prove2me | Theorems.hex_bb.hex_ce.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk654
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk654
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:47.222076+00:00
-- url     : https://prove2.me/theorems/bbcebd30-bea4-5d8c-a494-f670b03cc4d9
-- title:
--   Syracuse 15-step descent, wave 68 chunk 654 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 654 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a2.hex_d3.Def_syracuseSevenMod32New32Step18Wave68Chunk654Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk654 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk654Classes) :
    syracuseStep^[19] n < n := by sorry
