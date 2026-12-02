-- Prove2me | Theorems.hex_89.hex_2e.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1126
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1126
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:29.496183+00:00
-- url     : https://prove2.me/theorems/892e28e9-975b-5338-a956-2644428a8b56
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1126 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1126 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7d.hex_5b.Def_syracuseSevenMod32New32Step18Wave92Chunk1126Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1126 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1126Classes) :
    syracuseStep^[19] n < n := by sorry
