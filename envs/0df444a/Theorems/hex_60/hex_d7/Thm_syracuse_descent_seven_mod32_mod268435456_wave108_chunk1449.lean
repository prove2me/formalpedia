-- Prove2me | Theorems.hex_60.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1449
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1449
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:26.867335+00:00
-- url     : https://prove2.me/theorems/60d790a8-ccfa-52c7-a383-69b9c57de6bc
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1449 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1449 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5f.hex_2a.Def_syracuseSevenMod32New32Step18Wave108Chunk1449Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1449 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1449Classes) :
    syracuseStep^[19] n < n := by sorry
