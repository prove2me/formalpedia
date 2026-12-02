-- Prove2me | Theorems.hex_d7.hex_c4.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1117
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1117
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:08.583845+00:00
-- url     : https://prove2.me/theorems/d7c42274-7d56-591a-ab6b-d1b3f69c45d1
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1117 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1117 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_60.Def_syracuseSevenMod32New32Step18Wave91Chunk1117Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1117 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1117Classes) :
    syracuseStep^[19] n < n := by sorry
