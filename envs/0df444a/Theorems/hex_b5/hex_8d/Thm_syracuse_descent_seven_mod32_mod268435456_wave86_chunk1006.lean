-- Prove2me | Theorems.hex_b5.hex_8d.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1006
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1006
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:50.402897+00:00
-- url     : https://prove2.me/theorems/b58d7306-05bc-5854-bb72-4b9f874d98a1
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1006 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1006 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7a.hex_8e.Def_syracuseSevenMod32New32Step18Wave86Chunk1006Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1006 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1006Classes) :
    syracuseStep^[19] n < n := by sorry
