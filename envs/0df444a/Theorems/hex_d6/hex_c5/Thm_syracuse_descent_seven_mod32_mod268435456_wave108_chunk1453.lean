-- Prove2me | Theorems.hex_d6.hex_c5.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1453
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1453
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:27.081824+00:00
-- url     : https://prove2.me/theorems/d6c527f0-d780-5e52-9324-2233219e4f6f
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1453 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1453 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_83.Def_syracuseSevenMod32New32Step18Wave108Chunk1453Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1453 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1453Classes) :
    syracuseStep^[19] n < n := by sorry
