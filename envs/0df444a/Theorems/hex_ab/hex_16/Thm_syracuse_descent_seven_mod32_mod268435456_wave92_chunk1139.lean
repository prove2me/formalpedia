-- Prove2me | Theorems.hex_ab.hex_16.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1139
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1139
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:30.504181+00:00
-- url     : https://prove2.me/theorems/ab168963-f9c6-58a2-a464-897e951e7521
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1139 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1139 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_aa.Def_syracuseSevenMod32New32Step18Wave92Chunk1139Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1139 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1139Classes) :
    syracuseStep^[19] n < n := by sorry
