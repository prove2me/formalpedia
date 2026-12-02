-- Prove2me | Theorems.hex_6e.hex_13.Thm_syracuse_descent_seven_mod32_mod268435456_wave122_chunk1721
-- name    : syracuse_descent_seven_mod32_mod268435456_wave122_chunk1721
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:16:49.258261+00:00
-- url     : https://prove2.me/theorems/6e134aba-d22a-5f04-a481-25d54092a9f6
-- title:
--   Syracuse 15-step descent, wave 122 chunk 1721 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 122 chunk 1721 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_37.hex_8e.Def_syracuseSevenMod32New32Step18Wave122Chunk1721Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave122_chunk1721 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave122Chunk1721Classes) :
    syracuseStep^[19] n < n := by sorry
