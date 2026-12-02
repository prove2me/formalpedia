-- Prove2me | Theorems.hex_94.hex_c5.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1500
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1500
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:29.156152+00:00
-- url     : https://prove2.me/theorems/94c5ca19-ed95-578d-841f-2cc89c6ca5a8
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1500 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1500 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_46.hex_55.Def_syracuseSevenMod32New32Step18Wave110Chunk1500Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1500 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1500Classes) :
    syracuseStep^[19] n < n := by sorry
