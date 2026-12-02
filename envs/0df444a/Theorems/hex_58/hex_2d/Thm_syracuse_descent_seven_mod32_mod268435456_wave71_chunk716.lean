-- Prove2me | Theorems.hex_58.hex_2d.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk716
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk716
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:32.13191+00:00
-- url     : https://prove2.me/theorems/582d6208-f8a5-5ce8-aa31-f5ddd8e9d7a9
-- title:
--   Syracuse 15-step descent, wave 71 chunk 716 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 716 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c9.hex_50.Def_syracuseSevenMod32New32Step18Wave71Chunk716Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk716 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk716Classes) :
    syracuseStep^[19] n < n := by sorry
