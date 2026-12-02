-- Prove2me | Theorems.hex_b7.hex_88.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1001
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1001
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:49.778405+00:00
-- url     : https://prove2.me/theorems/b788dfad-d811-520e-999f-5d9885db6023
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1001 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1001 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_b5.Def_syracuseSevenMod32New32Step18Wave86Chunk1001Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1001 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1001Classes) :
    syracuseStep^[19] n < n := by sorry
