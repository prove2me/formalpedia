-- Prove2me | Theorems.hex_c6.hex_03.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1728
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1728
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:49.592271+00:00
-- url     : https://prove2.me/theorems/c60367a2-31ec-5752-b13c-246071df5575
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1728 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1728 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_72.Def_syracuseSevenMod32New32Step18Wave122Chunk1728Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1728 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1728Classes) :
    syracuseStep^[19] n < n := by sorry
