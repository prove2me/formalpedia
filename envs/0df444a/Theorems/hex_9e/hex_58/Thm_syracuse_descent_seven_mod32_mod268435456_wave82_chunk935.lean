-- Prove2me | Theorems.hex_9e.hex_58.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk935
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk935
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:25.62514+00:00
-- url     : https://prove2.me/theorems/9e58a04a-5708-5185-a20a-b7c6862a3edf
-- title:
--   Syracuse 15-step descent, wave 82 chunk 935 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 935 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_13.hex_69.Def_syracuseSevenMod32New32Step18Wave82Chunk935Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk935 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk935Classes) :
    syracuseStep^[19] n < n := by sorry
