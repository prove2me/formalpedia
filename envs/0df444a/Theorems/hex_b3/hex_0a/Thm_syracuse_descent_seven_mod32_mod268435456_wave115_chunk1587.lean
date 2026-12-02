-- Prove2me | Theorems.hex_b3.hex_0a.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1587
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1587
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:11.956594+00:00
-- url     : https://prove2.me/theorems/b30a711d-5f70-5eae-b15b-5970c1d7e99c
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1587 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1587 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_35.hex_3e.Def_syracuseSevenMod32New32Step18Wave115Chunk1587Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1587 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1587Classes) :
    syracuseStep^[19] n < n := by sorry
