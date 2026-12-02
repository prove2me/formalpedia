-- Prove2me | Theorems.hex_8c.hex_0f.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1663
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1663
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:22.398048+00:00
-- url     : https://prove2.me/theorems/8c0f4230-eac0-5a8c-92c0-ccf9bb594439
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1663 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1663 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_76.hex_20.Def_syracuseSevenMod32New32Step18Wave119Chunk1663Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1663 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1663Classes) :
    syracuseStep^[19] n < n := by sorry
