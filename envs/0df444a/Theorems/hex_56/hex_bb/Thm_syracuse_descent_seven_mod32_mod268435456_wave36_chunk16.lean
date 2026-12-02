-- Prove2me | Theorems.hex_56.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk16
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk16
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:37.344664+00:00
-- url     : https://prove2.me/theorems/56bb9bab-f2d0-59df-a2dd-86cfba9c77e8
-- title:
--   Syracuse 15-step descent, wave 36 chunk 16 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 16 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_36.hex_7f.Def_syracuseSevenMod32New32Step18Wave36Chunk16Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk16 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk16Classes) :
    syracuseStep^[19] n < n := by sorry
