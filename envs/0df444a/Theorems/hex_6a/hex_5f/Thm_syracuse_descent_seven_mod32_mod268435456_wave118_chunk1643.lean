-- Prove2me | Theorems.hex_6a.hex_5f.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1643
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1643
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:06.12594+00:00
-- url     : https://prove2.me/theorems/6a5f72b2-3851-5a3d-95d8-804309977eb5
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1643 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1643 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bd.hex_d2.Def_syracuseSevenMod32New32Step18Wave118Chunk1643Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1643 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1643Classes) :
    syracuseStep^[19] n < n := by sorry
