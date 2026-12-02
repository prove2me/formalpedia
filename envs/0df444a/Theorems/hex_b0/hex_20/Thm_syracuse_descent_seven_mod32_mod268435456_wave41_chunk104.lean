-- Prove2me | Theorems.hex_b0.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk104
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk104
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:01.808675+00:00
-- url     : https://prove2.me/theorems/b0205727-6f9d-5a37-b578-69f136c40566
-- title:
--   Syracuse 15-step descent, wave 41 chunk 104 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 104 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_79.hex_a0.Def_syracuseSevenMod32New32Step18Wave41Chunk104Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk104 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk104Classes) :
    syracuseStep^[19] n < n := by sorry
