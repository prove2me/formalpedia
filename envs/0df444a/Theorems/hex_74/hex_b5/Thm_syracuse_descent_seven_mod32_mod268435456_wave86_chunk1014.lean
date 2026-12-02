-- Prove2me | Theorems.hex_74.hex_b5.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1014
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1014
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:51.248153+00:00
-- url     : https://prove2.me/theorems/74b5572a-7e31-54d8-bbfd-4ac6033583f9
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1014 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1014 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_00.hex_b2.Def_syracuseSevenMod32New32Step18Wave86Chunk1014Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1014 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1014Classes) :
    syracuseStep^[19] n < n := by sorry
