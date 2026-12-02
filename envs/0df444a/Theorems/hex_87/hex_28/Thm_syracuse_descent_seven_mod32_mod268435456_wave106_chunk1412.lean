-- Prove2me | Theorems.hex_87.hex_28.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1412
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1412
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:56.598153+00:00
-- url     : https://prove2.me/theorems/87289556-d333-58d1-81ab-526e9f047c13
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1412 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1412 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_a8.Def_syracuseSevenMod32New32Step18Wave106Chunk1412Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1412 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1412Classes) :
    syracuseStep^[19] n < n := by sorry
