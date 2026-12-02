-- Prove2me | Theorems.hex_94.hex_b3.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1315
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1315
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:17.738302+00:00
-- url     : https://prove2.me/theorems/94b33d50-bcb6-597d-aab7-1ab9352bf969
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1315 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1315 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_35.hex_e6.Def_syracuseSevenMod32New32Step18Wave101Chunk1315Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1315 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1315Classes) :
    syracuseStep^[19] n < n := by sorry
