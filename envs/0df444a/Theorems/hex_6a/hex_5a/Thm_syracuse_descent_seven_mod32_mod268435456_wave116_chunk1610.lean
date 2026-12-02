-- Prove2me | Theorems.hex_6a.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1610
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1610
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:16.055855+00:00
-- url     : https://prove2.me/theorems/6a5aeb81-2435-58c9-add5-680dd7536838
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1610 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1610 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_84.Def_syracuseSevenMod32New32Step18Wave116Chunk1610Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1610 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1610Classes) :
    syracuseStep^[19] n < n := by sorry
