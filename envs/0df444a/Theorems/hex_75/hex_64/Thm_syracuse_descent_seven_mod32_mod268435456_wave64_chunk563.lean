-- Prove2me | Theorems.hex_75.hex_64.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk563
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk563
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:44.635964+00:00
-- url     : https://prove2.me/theorems/75645e0e-bb43-59c0-b4ce-e5e139c7feb0
-- title:
--   Syracuse 15-step descent, wave 64 chunk 563 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 563 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c5.hex_fc.Def_syracuseSevenMod32New32Step18Wave64Chunk563Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk563 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk563Classes) :
    syracuseStep^[19] n < n := by sorry
