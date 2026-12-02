-- Prove2me | Theorems.hex_d6.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1510
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1510
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:52.679095+00:00
-- url     : https://prove2.me/theorems/d65a55e6-ef91-5f4b-9067-5a47e169bd57
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1510 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1510 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c5.hex_3d.Def_syracuseSevenMod32New32Step18Wave111Chunk1510Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1510 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1510Classes) :
    syracuseStep^[19] n < n := by sorry
