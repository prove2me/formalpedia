-- Prove2me | Theorems.hex_8c.hex_44.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1636
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1636
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:48.151585+00:00
-- url     : https://prove2.me/theorems/8c449ea2-9d2e-5a4e-b018-1e3791ee2d1a
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1636 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1636 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_18.hex_a6.Def_syracuseSevenMod32New32Step18Wave117Chunk1636Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1636 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1636Classes) :
    syracuseStep^[19] n < n := by sorry
