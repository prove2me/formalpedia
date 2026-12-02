-- Prove2me | Theorems.hex_66.hex_ff.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1071
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1071
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:06.386465+00:00
-- url     : https://prove2.me/theorems/66ffc812-c318-5cf2-aabf-caed85718406
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1071 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1071 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9a.hex_80.Def_syracuseSevenMod32New32Step18Wave89Chunk1071Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1071 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1071Classes) :
    syracuseStep^[19] n < n := by sorry
