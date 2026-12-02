-- Prove2me | Theorems.hex_5a.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1487
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1487
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:27.344134+00:00
-- url     : https://prove2.me/theorems/5aa06787-7da0-5083-a5c3-3901b28a37cc
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1487 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1487 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ff.hex_45.Def_syracuseSevenMod32New32Step18Wave110Chunk1487Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1487 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1487Classes) :
    syracuseStep^[19] n < n := by sorry
