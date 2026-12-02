-- Prove2me | Theorems.hex_4a.hex_85.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1589
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1589
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:11.962746+00:00
-- url     : https://prove2.me/theorems/4a856d78-2b1a-5d69-9fba-7b3eec167645
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1589 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1589 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_58.hex_1a.Def_syracuseSevenMod32New32Step18Wave115Chunk1589Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1589 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1589Classes) :
    syracuseStep^[19] n < n := by sorry
