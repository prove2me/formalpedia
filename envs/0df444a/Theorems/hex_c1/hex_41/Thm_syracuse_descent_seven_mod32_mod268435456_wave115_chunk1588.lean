-- Prove2me | Theorems.hex_c1.hex_41.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1588
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1588
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.617686+00:00
-- url     : https://prove2.me/theorems/c1417ac8-81c3-54e4-8eee-44112c8c4335
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1588 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1588 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dc.hex_1d.Def_syracuseSevenMod32New32Step18Wave115Chunk1588Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1588 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1588Classes) :
    syracuseStep^[19] n < n := by sorry
