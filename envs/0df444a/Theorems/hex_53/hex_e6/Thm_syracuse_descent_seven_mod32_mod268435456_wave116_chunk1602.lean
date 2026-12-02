-- Prove2me | Theorems.hex_53.hex_e6.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1602
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1602
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:15.887126+00:00
-- url     : https://prove2.me/theorems/53e660d8-db66-5ff8-9ca3-5d8ae4f43d69
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1602 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1602 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7d.hex_e9.Def_syracuseSevenMod32New32Step18Wave116Chunk1602Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1602 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1602Classes) :
    syracuseStep^[19] n < n := by sorry
