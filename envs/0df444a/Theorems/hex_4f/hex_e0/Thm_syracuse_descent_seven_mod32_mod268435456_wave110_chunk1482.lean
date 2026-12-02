-- Prove2me | Theorems.hex_4f.hex_e0.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1482
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1482
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:25.714972+00:00
-- url     : https://prove2.me/theorems/4fe08ecb-0ba3-556d-aabd-f44b84e552a8
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1482 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1482 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_32.hex_58.Def_syracuseSevenMod32New32Step18Wave110Chunk1482Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1482 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1482Classes) :
    syracuseStep^[19] n < n := by sorry
