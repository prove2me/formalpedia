-- Prove2me | Theorems.hex_c5.hex_18.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1011
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1011
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:50.041591+00:00
-- url     : https://prove2.me/theorems/c5189846-c2e3-51a3-be96-c0e29efff347
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1011 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1011 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7f.hex_47.Def_syracuseSevenMod32New32Step18Wave86Chunk1011Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1011 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1011Classes) :
    syracuseStep^[19] n < n := by sorry
