-- Prove2me | Theorems.hex_d0.hex_3b.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1459
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1459
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:28.081852+00:00
-- url     : https://prove2.me/theorems/d03bf861-db0c-5d3a-b466-7d7731c27de6
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1459 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1459 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a2.hex_55.Def_syracuseSevenMod32New32Step18Wave108Chunk1459Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1459 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1459Classes) :
    syracuseStep^[19] n < n := by sorry
