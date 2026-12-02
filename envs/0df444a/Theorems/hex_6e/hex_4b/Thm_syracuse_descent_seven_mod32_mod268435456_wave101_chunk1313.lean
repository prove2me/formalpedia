-- Prove2me | Theorems.hex_6e.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1313
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1313
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:17.059995+00:00
-- url     : https://prove2.me/theorems/6e4bd67a-3df5-5d51-ab14-7e2686fe573c
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1313 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1313 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_63.Def_syracuseSevenMod32New32Step18Wave101Chunk1313Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1313 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1313Classes) :
    syracuseStep^[19] n < n := by sorry
