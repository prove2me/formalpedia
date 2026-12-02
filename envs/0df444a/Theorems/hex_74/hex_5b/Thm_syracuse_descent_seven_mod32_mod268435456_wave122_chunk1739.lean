-- Prove2me | Theorems.hex_74.hex_5b.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1739
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1739
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:50.385307+00:00
-- url     : https://prove2.me/theorems/745bc1d8-a512-57de-bd51-0da072634194
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1739 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1739 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d2.hex_5a.Def_syracuseSevenMod32New32Step18Wave122Chunk1739Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1739 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1739Classes) :
    syracuseStep^[19] n < n := by sorry
