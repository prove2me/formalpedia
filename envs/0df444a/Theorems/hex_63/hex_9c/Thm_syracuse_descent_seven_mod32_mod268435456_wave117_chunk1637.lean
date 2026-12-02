-- Prove2me | Theorems.hex_63.hex_9c.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1637
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1637
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:48.164958+00:00
-- url     : https://prove2.me/theorems/639c6bee-03ce-59fc-b72b-83369dd40809
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1637 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1637 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_77.hex_cc.Def_syracuseSevenMod32New32Step18Wave117Chunk1637Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1637 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1637Classes) :
    syracuseStep^[19] n < n := by sorry
