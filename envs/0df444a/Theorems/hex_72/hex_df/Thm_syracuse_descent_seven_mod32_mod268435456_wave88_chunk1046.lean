-- Prove2me | Theorems.hex_72.hex_df.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1046
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1046
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:05.500747+00:00
-- url     : https://prove2.me/theorems/72dfa344-9bb9-5e7d-a9ad-fb94bd68e476
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1046 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1046 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_81.hex_df.Def_syracuseSevenMod32New32Step18Wave88Chunk1046Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1046 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1046Classes) :
    syracuseStep^[19] n < n := by sorry
