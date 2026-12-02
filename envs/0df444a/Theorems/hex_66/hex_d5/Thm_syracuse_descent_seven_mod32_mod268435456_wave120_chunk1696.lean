-- Prove2me | Theorems.hex_66.hex_d5.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1696
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1696
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:35.070437+00:00
-- url     : https://prove2.me/theorems/66d56dc0-846a-52f8-b9b0-2dc2585fff37
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1696 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1696 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_dd.Def_syracuseSevenMod32New32Step18Wave120Chunk1696Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1696 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1696Classes) :
    syracuseStep^[19] n < n := by sorry
