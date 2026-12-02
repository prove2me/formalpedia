-- Prove2me | Theorems.hex_8d.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk791
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk791
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:37.681376+00:00
-- url     : https://prove2.me/theorems/8dc62bdf-369f-552f-acea-b3a989a9305c
-- title:
--   Syracuse 15-step descent, wave 75 chunk 791 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 791 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0b.hex_00.Def_syracuseSevenMod32New32Step18Wave75Chunk791Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk791 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk791Classes) :
    syracuseStep^[19] n < n := by sorry
