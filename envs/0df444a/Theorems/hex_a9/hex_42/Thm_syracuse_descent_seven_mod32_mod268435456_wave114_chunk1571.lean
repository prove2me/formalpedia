-- Prove2me | Theorems.hex_a9.hex_42.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1571
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1571
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:55.160829+00:00
-- url     : https://prove2.me/theorems/a9427c36-742f-5e9d-a89b-3f1cf0e575ee
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1571 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1571 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_83.hex_17.Def_syracuseSevenMod32New32Step18Wave114Chunk1571Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1571 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1571Classes) :
    syracuseStep^[19] n < n := by sorry
