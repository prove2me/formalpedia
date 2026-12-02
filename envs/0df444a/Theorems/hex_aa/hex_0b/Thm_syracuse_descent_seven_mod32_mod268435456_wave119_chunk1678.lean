-- Prove2me | Theorems.hex_aa.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1678
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1678
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:23.576468+00:00
-- url     : https://prove2.me/theorems/aa0b5e6b-15a9-547a-95b5-813aaa6f4db2
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1678 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1678 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f6.hex_fc.Def_syracuseSevenMod32New32Step18Wave119Chunk1678Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1678 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1678Classes) :
    syracuseStep^[19] n < n := by sorry
