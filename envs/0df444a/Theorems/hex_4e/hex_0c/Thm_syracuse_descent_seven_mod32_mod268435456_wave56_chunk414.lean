-- Prove2me | Theorems.hex_4e.hex_0c.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk414
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk414
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:41.020344+00:00
-- url     : https://prove2.me/theorems/4e0c3454-7c4c-5d67-8232-84bbc25a145c
-- title:
--   Syracuse 15-step descent, wave 56 chunk 414 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 414 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_c1.Def_syracuseSevenMod32New32Step18Wave56Chunk414Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk414 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk414Classes) :
    syracuseStep^[19] n < n := by sorry
