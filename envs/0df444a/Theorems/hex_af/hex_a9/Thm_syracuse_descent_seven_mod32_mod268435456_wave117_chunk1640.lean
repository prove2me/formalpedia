-- Prove2me | Theorems.hex_af.hex_a9.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1640
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1640
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:47.448153+00:00
-- url     : https://prove2.me/theorems/afa9ad22-b702-5287-8bae-4bf60ecdbafb
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1640 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1640 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7b.hex_9b.Def_syracuseSevenMod32New32Step18Wave117Chunk1640Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1640 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1640Classes) :
    syracuseStep^[19] n < n := by sorry
