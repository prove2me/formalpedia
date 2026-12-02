-- Prove2me | Theorems.hex_5f.hex_ef.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk415
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk415
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:40.740161+00:00
-- url     : https://prove2.me/theorems/5fefac5d-eac0-57eb-a9b2-21e1d08cf8c4
-- title:
--   Syracuse 15-step descent, wave 56 chunk 415 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 415 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1f.hex_07.Def_syracuseSevenMod32New32Step18Wave56Chunk415Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk415 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk415Classes) :
    syracuseStep^[19] n < n := by sorry
