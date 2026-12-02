-- Prove2me | Theorems.hex_76.hex_47.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk139
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk139
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:36.985183+00:00
-- url     : https://prove2.me/theorems/76476d8a-68d8-5d2d-8af0-aa000cc1a301
-- title:
--   Syracuse 15-step descent, wave 26 chunk 139 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 139 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_e6.Def_syracuseSevenMod32New30Step14Wave26Chunk139Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk139 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk139Classes) :
    syracuseStep^[15] n < n := by sorry
