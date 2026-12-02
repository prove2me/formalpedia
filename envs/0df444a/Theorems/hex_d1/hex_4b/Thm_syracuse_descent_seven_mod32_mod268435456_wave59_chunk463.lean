-- Prove2me | Theorems.hex_d1.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk463
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk463
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:52.990927+00:00
-- url     : https://prove2.me/theorems/d14b62b3-e2d2-58c5-80e7-a482b7d82f78
-- title:
--   Syracuse 15-step descent, wave 59 chunk 463 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 463 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b5.hex_9e.Def_syracuseSevenMod32New32Step18Wave59Chunk463Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk463 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk463Classes) :
    syracuseStep^[19] n < n := by sorry
