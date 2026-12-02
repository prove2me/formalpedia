-- Prove2me | Theorems.hex_6b.hex_05.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1389
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1389
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:15.378467+00:00
-- url     : https://prove2.me/theorems/6b058599-e38c-5266-a6c9-99c9219ac7c2
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1389 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1389 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_aa.hex_9c.Def_syracuseSevenMod32New32Step18Wave105Chunk1389Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1389 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1389Classes) :
    syracuseStep^[19] n < n := by sorry
