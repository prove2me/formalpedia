-- Prove2me | Theorems.hex_5f.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1538
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1538
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:12.597204+00:00
-- url     : https://prove2.me/theorems/5f7a0ff3-5a55-53ab-b9be-cd57c305b119
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1538 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1538 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ab.hex_9a.Def_syracuseSevenMod32New32Step18Wave112Chunk1538Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1538 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1538Classes) :
    syracuseStep^[19] n < n := by sorry
