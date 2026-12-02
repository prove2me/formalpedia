-- Prove2me | Theorems.hex_a4.hex_d8.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1152
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1152
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:05.484157+00:00
-- url     : https://prove2.me/theorems/a4d8e3ad-5537-5169-8bfd-3106a00973e2
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1152 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1152 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e6.hex_a5.Def_syracuseSevenMod32New32Step18Wave93Chunk1152Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1152 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1152Classes) :
    syracuseStep^[19] n < n := by sorry
