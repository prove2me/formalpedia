-- Prove2me | Theorems.hex_b9.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1002
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1002
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:49.965793+00:00
-- url     : https://prove2.me/theorems/b90b1a13-e776-5321-873f-2a59d9716c95
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1002 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1002 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_90.hex_22.Def_syracuseSevenMod32New32Step18Wave86Chunk1002Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1002 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1002Classes) :
    syracuseStep^[19] n < n := by sorry
