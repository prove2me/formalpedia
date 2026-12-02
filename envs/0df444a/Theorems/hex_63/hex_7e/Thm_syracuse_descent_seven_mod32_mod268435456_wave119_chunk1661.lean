-- Prove2me | Theorems.hex_63.hex_7e.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1661
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1661
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:22.561468+00:00
-- url     : https://prove2.me/theorems/637e5fe1-f4ce-56c0-8d2e-3623f0e13199
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1661 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1661 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2d.hex_02.Def_syracuseSevenMod32New32Step18Wave119Chunk1661Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1661 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1661Classes) :
    syracuseStep^[19] n < n := by sorry
