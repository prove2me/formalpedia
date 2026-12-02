-- Prove2me | Theorems.hex_a8.hex_b6.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1342
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1342
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:48.614235+00:00
-- url     : https://prove2.me/theorems/a8b6e466-9882-5099-9cf7-dec01c3ac687
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1342 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1342 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_67.hex_36.Def_syracuseSevenMod32New32Step18Wave103Chunk1342Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1342 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1342Classes) :
    syracuseStep^[19] n < n := by sorry
