-- Prove2me | Theorems.hex_65.hex_02.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk931
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk931
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:24.541149+00:00
-- url     : https://prove2.me/theorems/6502ae22-e8e7-5a24-9dd4-a8da1ac2cf42
-- title:
--   Syracuse 15-step descent, wave 82 chunk 931 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 931 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a5.hex_8a.Def_syracuseSevenMod32New32Step18Wave82Chunk931Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk931 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk931Classes) :
    syracuseStep^[19] n < n := by sorry
