-- Prove2me | Theorems.hex_5f.hex_19.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1401
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1401
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:54.76218+00:00
-- url     : https://prove2.me/theorems/5f192664-e45b-5578-a8fc-d4ae1abb3c6b
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1401 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1401 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0b.hex_93.Def_syracuseSevenMod32New32Step18Wave106Chunk1401Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1401 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1401Classes) :
    syracuseStep^[19] n < n := by sorry
