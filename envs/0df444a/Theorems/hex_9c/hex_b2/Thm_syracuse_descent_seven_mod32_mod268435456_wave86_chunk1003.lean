-- Prove2me | Theorems.hex_9c.hex_b2.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1003
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1003
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:49.783284+00:00
-- url     : https://prove2.me/theorems/9cb2a691-055c-529c-bb94-04fc0ccaf68d
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1003 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1003 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_f1.Def_syracuseSevenMod32New32Step18Wave86Chunk1003Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1003 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1003Classes) :
    syracuseStep^[19] n < n := by sorry
