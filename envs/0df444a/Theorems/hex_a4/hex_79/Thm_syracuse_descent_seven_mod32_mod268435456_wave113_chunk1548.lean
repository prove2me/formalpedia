-- Prove2me | Theorems.hex_a4.hex_79.Thm_syracuse_descent_seven_mod32_mod268435456_wave113_chunk1548
-- name    : syracuse_descent_seven_mod32_mod268435456_wave113_chunk1548
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:34:34.506978+00:00
-- url     : https://prove2.me/theorems/a479f67b-397d-5486-85c7-7258fb0991ba
-- title:
--   Syracuse 15-step descent, wave 113 chunk 1548 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 113 chunk 1548 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_7c.Def_syracuseSevenMod32New32Step18Wave113Chunk1548Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave113_chunk1548 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave113Chunk1548Classes) :
    syracuseStep^[19] n < n := by sorry
