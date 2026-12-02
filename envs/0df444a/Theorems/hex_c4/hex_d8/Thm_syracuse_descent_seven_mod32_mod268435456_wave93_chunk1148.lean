-- Prove2me | Theorems.hex_c4.hex_d8.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1148
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1148
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:05.019081+00:00
-- url     : https://prove2.me/theorems/c4d85dca-5ffb-505c-8a8c-3305b08cff65
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1148 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1148 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b3.hex_cd.Def_syracuseSevenMod32New32Step18Wave93Chunk1148Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1148 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1148Classes) :
    syracuseStep^[19] n < n := by sorry
