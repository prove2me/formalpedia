-- Prove2me | Theorems.hex_9f.hex_8b.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1434
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1434
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:09.050242+00:00
-- url     : https://prove2.me/theorems/9f8bbaa7-604b-5087-ae20-bc8c1fa394b5
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1434 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1434 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3b.hex_20.Def_syracuseSevenMod32New32Step18Wave107Chunk1434Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1434 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1434Classes) :
    syracuseStep^[19] n < n := by sorry
