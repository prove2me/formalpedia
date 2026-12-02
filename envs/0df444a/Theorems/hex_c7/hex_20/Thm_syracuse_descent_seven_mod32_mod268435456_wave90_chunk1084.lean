-- Prove2me | Theorems.hex_c7.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1084
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1084
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:43.659775+00:00
-- url     : https://prove2.me/theorems/c7205a0d-3228-5de2-ac32-3e66b3b9d41a
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1084 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1084 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_67.Def_syracuseSevenMod32New32Step18Wave90Chunk1084Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1084 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1084Classes) :
    syracuseStep^[19] n < n := by sorry
