-- Prove2me | Theorems.hex_88.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk05
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk05
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:35.221183+00:00
-- url     : https://prove2.me/theorems/885a6a73-57cb-50bf-b401-4e0b0c034a14
-- title:
--   Syracuse 15-step descent, wave 36 chunk 5 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 5 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e9.hex_cf.Def_syracuseSevenMod32New32Step18Wave36Chunk05Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk05 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk05Classes) :
    syracuseStep^[19] n < n := by sorry
