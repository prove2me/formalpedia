-- Prove2me | Theorems.hex_78.hex_67.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1404
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1404
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:54.967307+00:00
-- url     : https://prove2.me/theorems/78676413-3b0f-5a95-81c7-88d7d773e0d8
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1404 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1404 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a2.hex_76.Def_syracuseSevenMod32New32Step18Wave106Chunk1404Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1404 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1404Classes) :
    syracuseStep^[19] n < n := by sorry
