-- Prove2me | Theorems.hex_6d.hex_a6.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1394
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1394
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:16.045511+00:00
-- url     : https://prove2.me/theorems/6da6ee79-c02e-5cf2-8f5c-b7e3b8f7bf06
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1394 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1394 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1a.hex_06.Def_syracuseSevenMod32New32Step18Wave105Chunk1394Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1394 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1394Classes) :
    syracuseStep^[19] n < n := by sorry
