-- Prove2me | Theorems.hex_4d.hex_a6.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk478
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk478
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:55.198068+00:00
-- url     : https://prove2.me/theorems/4da6b1be-6336-5b4a-a0c4-e463dc38b19b
-- title:
--   Syracuse 15-step descent, wave 59 chunk 478 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 478 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_38.hex_39.Def_syracuseSevenMod32New32Step18Wave59Chunk478Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk478 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk478Classes) :
    syracuseStep^[19] n < n := by sorry
