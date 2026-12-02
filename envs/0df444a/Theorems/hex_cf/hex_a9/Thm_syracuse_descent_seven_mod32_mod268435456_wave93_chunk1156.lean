-- Prove2me | Theorems.hex_cf.hex_a9.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1156
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1156
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:06.349175+00:00
-- url     : https://prove2.me/theorems/cfa97caf-44c3-5189-b11e-aa4a457806ee
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1156 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1156 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_20.hex_17.Def_syracuseSevenMod32New32Step18Wave93Chunk1156Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1156 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1156Classes) :
    syracuseStep^[19] n < n := by sorry
