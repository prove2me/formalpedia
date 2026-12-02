-- Prove2me | Theorems.hex_9a.hex_62.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1387
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1387
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:14.93718+00:00
-- url     : https://prove2.me/theorems/9a626794-b6de-5ab0-b8cb-a1caf9966200
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1387 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1387 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dc.hex_87.Def_syracuseSevenMod32New32Step18Wave105Chunk1387Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1387 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1387Classes) :
    syracuseStep^[19] n < n := by sorry
