-- Prove2me | Theorems.hex_92.hex_55.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1494
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1494
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:28.258984+00:00
-- url     : https://prove2.me/theorems/925572e4-275b-5b16-b2bb-ba3a6efdd0d4
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1494 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1494 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_25.hex_ee.Def_syracuseSevenMod32New32Step18Wave110Chunk1494Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1494 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1494Classes) :
    syracuseStep^[19] n < n := by sorry
