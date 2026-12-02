-- Prove2me | Theorems.hex_4e.hex_b9.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk806
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk806
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:06.869091+00:00
-- url     : https://prove2.me/theorems/4eb92c57-7878-5e8f-88d6-132d2f919f93
-- title:
--   Syracuse 15-step descent, wave 76 chunk 806 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 806 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_06.hex_12.Def_syracuseSevenMod32New32Step18Wave76Chunk806Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk806 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk806Classes) :
    syracuseStep^[19] n < n := by sorry
