-- Prove2me | Theorems.hex_a4.hex_31.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1560
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1560
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:36.672947+00:00
-- url     : https://prove2.me/theorems/a4316800-f494-5481-9e3b-c9b245253b21
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1560 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1560 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a3.hex_a5.Def_syracuseSevenMod32New32Step18Wave113Chunk1560Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1560 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1560Classes) :
    syracuseStep^[19] n < n := by sorry
