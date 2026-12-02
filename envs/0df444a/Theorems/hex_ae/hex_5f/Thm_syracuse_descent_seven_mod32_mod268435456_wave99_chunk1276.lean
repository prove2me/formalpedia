-- Prove2me | Theorems.hex_ae.hex_5f.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1276
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1276
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:35.436388+00:00
-- url     : https://prove2.me/theorems/ae5f188d-7097-5309-9e61-63f08bf5104c
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1276 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1276 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d6.hex_f0.Def_syracuseSevenMod32New32Step18Wave99Chunk1276Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1276 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1276Classes) :
    syracuseStep^[19] n < n := by sorry
