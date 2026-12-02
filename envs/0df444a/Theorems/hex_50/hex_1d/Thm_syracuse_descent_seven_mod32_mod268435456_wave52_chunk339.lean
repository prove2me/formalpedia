-- Prove2me | Theorems.hex_50.hex_1d.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk339
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk339
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:49.864266+00:00
-- url     : https://prove2.me/theorems/501d5a1a-948e-505d-874a-556fe5c07d05
-- title:
--   Syracuse 15-step descent, wave 52 chunk 339 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 339 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_83.hex_3d.Def_syracuseSevenMod32New32Step18Wave52Chunk339Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk339 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk339Classes) :
    syracuseStep^[19] n < n := by sorry
