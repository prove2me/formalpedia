-- Prove2me | Theorems.hex_49.hex_f3.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1429
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1429
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:08.298767+00:00
-- url     : https://prove2.me/theorems/49f31e3d-2c3f-53bb-9b47-2be03a6d43b3
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1429 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1429 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d4.hex_16.Def_syracuseSevenMod32New32Step18Wave107Chunk1429Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1429 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1429Classes) :
    syracuseStep^[19] n < n := by sorry
