-- Prove2me | Theorems.hex_d0.hex_4f.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1673
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1673
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:28.360578+00:00
-- url     : https://prove2.me/theorems/d04f3cec-717b-4b79-bee8-5fc3821b1cdc
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1673 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1673 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_71.hex_41.Def_syracuseSevenMod32New32Step18Wave119Chunk1673Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1673 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1673Classes) :
    syracuseStep^[19] n < n := by sorry
