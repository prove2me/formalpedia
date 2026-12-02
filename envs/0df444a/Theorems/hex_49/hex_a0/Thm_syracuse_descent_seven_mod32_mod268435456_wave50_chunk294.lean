-- Prove2me | Theorems.hex_49.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk294
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk294
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:51.477565+00:00
-- url     : https://prove2.me/theorems/49a0d52b-b379-5310-8345-e50030f3d2b6
-- title:
--   Syracuse 15-step descent, wave 50 chunk 294 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 294 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_67.hex_b8.Def_syracuseSevenMod32New32Step18Wave50Chunk294Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk294 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk294Classes) :
    syracuseStep^[19] n < n := by sorry
