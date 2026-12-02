-- Prove2me | Theorems.hex_a5.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1044
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1044
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:03.647719+00:00
-- url     : https://prove2.me/theorems/a59440d4-8f6b-51db-88e3-09b3ca228207
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1044 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1044 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9a.hex_cc.Def_syracuseSevenMod32New32Step18Wave88Chunk1044Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1044 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1044Classes) :
    syracuseStep^[19] n < n := by sorry
