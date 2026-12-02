-- Prove2me | Theorems.hex_a3.hex_29.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk867
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk867
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:23.36882+00:00
-- url     : https://prove2.me/theorems/a329bc34-1693-5a30-b897-1ebc9e95d369
-- title:
--   Syracuse 15-step descent, wave 79 chunk 867 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 867 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f9.hex_ea.Def_syracuseSevenMod32New32Step18Wave79Chunk867Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk867 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk867Classes) :
    syracuseStep^[19] n < n := by sorry
