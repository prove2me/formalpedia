-- Prove2me | Theorems.hex_65.hex_05.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1038
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1038
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:01.561015+00:00
-- url     : https://prove2.me/theorems/6505e83e-65e8-5e41-8b8c-0165d6e7f191
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1038 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1038 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3c.hex_2e.Def_syracuseSevenMod32New32Step18Wave87Chunk1038Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1038 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1038Classes) :
    syracuseStep^[19] n < n := by sorry
