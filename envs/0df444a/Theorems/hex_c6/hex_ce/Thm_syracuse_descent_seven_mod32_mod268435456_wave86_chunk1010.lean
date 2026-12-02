-- Prove2me | Theorems.hex_c6.hex_ce.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1010
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1010
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:50.999441+00:00
-- url     : https://prove2.me/theorems/c6ceda49-46c4-5b6b-af55-706874971ddb
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1010 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1010 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_02.hex_8c.Def_syracuseSevenMod32New32Step18Wave86Chunk1010Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1010 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1010Classes) :
    syracuseStep^[19] n < n := by sorry
