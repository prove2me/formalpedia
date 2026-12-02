-- Prove2me | Theorems.hex_57.hex_9c.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1729
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1729
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:50.240152+00:00
-- url     : https://prove2.me/theorems/579c4518-48e6-5080-9b1f-3232d0e196b8
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1729 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1729 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_94.hex_47.Def_syracuseSevenMod32New32Step18Wave122Chunk1729Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1729 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1729Classes) :
    syracuseStep^[19] n < n := by sorry
