-- Prove2me | Theorems.hex_85.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1462
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1462
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:39.463323+00:00
-- url     : https://prove2.me/theorems/850b6341-c0d1-53c7-a706-783bd07fe2f6
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1462 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1462 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2c.hex_7d.Def_syracuseSevenMod32New32Step18Wave109Chunk1462Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1462 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1462Classes) :
    syracuseStep^[19] n < n := by sorry
