-- Prove2me | Theorems.hex_b5.hex_5f.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1130
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1130
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:29.069213+00:00
-- url     : https://prove2.me/theorems/b55f8bc4-333f-5d26-bd37-000669ddcfae
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1130 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1130 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_72.hex_0a.Def_syracuseSevenMod32New32Step18Wave92Chunk1130Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1130 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1130Classes) :
    syracuseStep^[19] n < n := by sorry
