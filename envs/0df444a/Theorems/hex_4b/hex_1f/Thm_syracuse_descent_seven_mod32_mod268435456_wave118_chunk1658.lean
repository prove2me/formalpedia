-- Prove2me | Theorems.hex_4b.hex_1f.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1658
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1658
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:07.519158+00:00
-- url     : https://prove2.me/theorems/4b1fb5ba-3d8c-50ed-8a12-74053dcb73ef
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1658 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1658 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c5.hex_a5.Def_syracuseSevenMod32New32Step18Wave118Chunk1658Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1658 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1658Classes) :
    syracuseStep^[19] n < n := by sorry
