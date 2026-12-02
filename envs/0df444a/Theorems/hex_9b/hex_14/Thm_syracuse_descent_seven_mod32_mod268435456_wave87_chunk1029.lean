-- Prove2me | Theorems.hex_9b.hex_14.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1029
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1029
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:01.333034+00:00
-- url     : https://prove2.me/theorems/9b1454fe-5212-5030-81b1-4a614de23a37
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1029 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1029 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_2e.Def_syracuseSevenMod32New32Step18Wave87Chunk1029Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1029 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1029Classes) :
    syracuseStep^[19] n < n := by sorry
