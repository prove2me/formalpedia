-- Prove2me | Theorems.hex_a6.hex_5d.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk762
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk762
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:09.966076+00:00
-- url     : https://prove2.me/theorems/a65df6c8-a472-5762-aba2-7a6fd5026e79
-- title:
--   Syracuse 15-step descent, wave 74 chunk 762 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 762 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d1.hex_fa.Def_syracuseSevenMod32New32Step18Wave74Chunk762Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk762 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk762Classes) :
    syracuseStep^[19] n < n := by sorry
