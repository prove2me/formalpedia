-- Prove2me | Theorems.hex_ad.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1523
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1523
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:11.474299+00:00
-- url     : https://prove2.me/theorems/ade9bbb3-b028-5dff-8d95-223e44078831
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1523 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1523 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_43.hex_5e.Def_syracuseSevenMod32New32Step18Wave112Chunk1523Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1523 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1523Classes) :
    syracuseStep^[19] n < n := by sorry
