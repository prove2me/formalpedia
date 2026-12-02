-- Prove2me | Theorems.hex_b4.hex_be.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk67
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk67
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:45.574872+00:00
-- url     : https://prove2.me/theorems/b4bece4b-ccbf-54b9-9a5d-cd26f4c0f187
-- title:
--   Syracuse 15-step descent, wave 23 chunk 67 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 67 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f5.hex_e3.Def_syracuseSevenMod32New30Step14Wave23Chunk67Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk67 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk67Classes) :
    syracuseStep^[15] n < n := by sorry
