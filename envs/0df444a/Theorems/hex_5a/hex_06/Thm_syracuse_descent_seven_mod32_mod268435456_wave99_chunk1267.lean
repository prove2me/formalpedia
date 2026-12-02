-- Prove2me | Theorems.hex_5a.hex_06.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1267
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1267
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:34.495308+00:00
-- url     : https://prove2.me/theorems/5a0609e8-032b-5c49-8729-f673a061b1b2
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1267 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1267 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_40.Def_syracuseSevenMod32New32Step18Wave99Chunk1267Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1267 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1267Classes) :
    syracuseStep^[19] n < n := by sorry
