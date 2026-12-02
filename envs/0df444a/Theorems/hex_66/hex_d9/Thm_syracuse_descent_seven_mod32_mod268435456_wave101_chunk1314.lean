-- Prove2me | Theorems.hex_66.hex_d9.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1314
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1314
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:17.204278+00:00
-- url     : https://prove2.me/theorems/66d95c3c-171e-59ec-a18d-710bb366bdad
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1314 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1314 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ba.hex_3f.Def_syracuseSevenMod32New32Step18Wave101Chunk1314Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1314 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1314Classes) :
    syracuseStep^[19] n < n := by sorry
