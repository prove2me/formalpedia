-- Prove2me | Theorems.hex_a4.hex_9f.Thm_syracuse_descent_seven_mod32_mod268435456_wave90_chunk1085
-- name    : syracuse_descent_seven_mod32_mod268435456_wave90_chunk1085
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:15:43.666919+00:00
-- url     : https://prove2.me/theorems/a49f11c7-63be-5b2d-be0c-57f07e4731d4
-- title:
--   Syracuse 15-step descent, wave 90 chunk 1085 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 90 chunk 1085 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b5.hex_12.Def_syracuseSevenMod32New32Step18Wave90Chunk1085Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave90_chunk1085 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave90Chunk1085Classes) :
    syracuseStep^[19] n < n := by sorry
