-- Prove2me | Theorems.hex_87.hex_54.Thm_syracuse_descent_seven_mod32_mod268435456_wave66_chunk612
-- name    : syracuse_descent_seven_mod32_mod268435456_wave66_chunk612
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:55:26.68016+00:00
-- url     : https://prove2.me/theorems/8754e72f-b369-5905-9fef-224e8d0154df
-- title:
--   Syracuse 15-step descent, wave 66 chunk 612 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 66 chunk 612 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fc.hex_fa.Def_syracuseSevenMod32New32Step18Wave66Chunk612Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave66_chunk612 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave66Chunk612Classes) :
    syracuseStep^[19] n < n := by sorry
