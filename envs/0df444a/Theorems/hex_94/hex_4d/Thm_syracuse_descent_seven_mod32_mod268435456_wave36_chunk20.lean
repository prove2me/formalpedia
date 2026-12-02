-- Prove2me | Theorems.hex_94.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk20
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk20
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:38.047071+00:00
-- url     : https://prove2.me/theorems/944d9d89-bba2-51a3-b277-ab7ffe4a673a
-- title:
--   Syracuse 15-step descent, wave 36 chunk 20 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 20 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c3.hex_fc.Def_syracuseSevenMod32New32Step18Wave36Chunk20Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk20 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk20Classes) :
    syracuseStep^[19] n < n := by sorry
