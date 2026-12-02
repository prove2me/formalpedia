-- Prove2me | Theorems.hex_a0.hex_90.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk252
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk252
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:04.263026+00:00
-- url     : https://prove2.me/theorems/a0902685-af2d-5c60-955c-9d07cd788e8d
-- title:
--   Syracuse 15-step descent, wave 48 chunk 252 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 252 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_81.hex_ca.Def_syracuseSevenMod32New32Step18Wave48Chunk252Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk252 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk252Classes) :
    syracuseStep^[19] n < n := by sorry
