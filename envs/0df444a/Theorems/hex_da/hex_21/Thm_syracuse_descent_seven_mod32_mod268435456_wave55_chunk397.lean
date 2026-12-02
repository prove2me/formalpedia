-- Prove2me | Theorems.hex_da.hex_21.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk397
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk397
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.724151+00:00
-- url     : https://prove2.me/theorems/da21ac79-6e4d-57f4-8a38-2676485c26c1
-- title:
--   Syracuse 15-step descent, wave 55 chunk 397 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 397 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_06.hex_ca.Def_syracuseSevenMod32New32Step18Wave55Chunk397Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk397 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk397Classes) :
    syracuseStep^[19] n < n := by sorry
