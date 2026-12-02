-- Prove2me | Theorems.hex_63.hex_c2.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk13
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk13
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:36.32415+00:00
-- url     : https://prove2.me/theorems/63c2d215-2244-511b-9554-bc72d18e634d
-- title:
--   Syracuse 15-step descent, wave 36 chunk 13 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 13 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_28.hex_5a.Def_syracuseSevenMod32New32Step18Wave36Chunk13Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk13 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk13Classes) :
    syracuseStep^[19] n < n := by sorry
