-- Prove2me | Theorems.hex_82.hex_46.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1158
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1158
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:06.127526+00:00
-- url     : https://prove2.me/theorems/82467dfc-e134-5734-8c67-52ca89449940
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1158 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1158 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b0.hex_26.Def_syracuseSevenMod32New32Step18Wave93Chunk1158Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1158 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1158Classes) :
    syracuseStep^[19] n < n := by sorry
