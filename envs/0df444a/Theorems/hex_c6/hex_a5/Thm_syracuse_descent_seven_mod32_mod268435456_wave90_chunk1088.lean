-- Prove2me | Theorems.hex_c6.hex_a5.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1088
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1088
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:44.118272+00:00
-- url     : https://prove2.me/theorems/c6a5e3f5-e3a9-51c2-be1b-90167412145b
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1088 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1088 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_56.hex_86.Def_syracuseSevenMod32New32Step18Wave90Chunk1088Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1088 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1088Classes) :
    syracuseStep^[19] n < n := by sorry
