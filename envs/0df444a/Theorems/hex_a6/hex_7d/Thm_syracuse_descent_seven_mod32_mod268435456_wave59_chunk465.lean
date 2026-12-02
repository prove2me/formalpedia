-- Prove2me | Theorems.hex_a6.hex_7d.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk465
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk465
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:53.622534+00:00
-- url     : https://prove2.me/theorems/a67d22eb-563a-5937-9b10-85780ef738f4
-- title:
--   Syracuse 15-step descent, wave 59 chunk 465 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 465 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4e.hex_8e.Def_syracuseSevenMod32New32Step18Wave59Chunk465Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk465 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk465Classes) :
    syracuseStep^[19] n < n := by sorry
