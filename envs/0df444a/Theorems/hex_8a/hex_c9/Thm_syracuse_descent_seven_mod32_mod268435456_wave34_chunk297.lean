-- Prove2me | Theorems.hex_8a.hex_c9.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk297
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk297
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:03.664827+00:00
-- url     : https://prove2.me/theorems/8ac9973b-4b73-59db-af03-551869d6d799
-- title:
--   Syracuse 15-step descent, wave 34 chunk 297 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 297 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f0.hex_b8.Def_syracuseSevenMod32New30Step14Wave34Chunk297Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk297 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk297Classes) :
    syracuseStep^[15] n < n := by sorry
