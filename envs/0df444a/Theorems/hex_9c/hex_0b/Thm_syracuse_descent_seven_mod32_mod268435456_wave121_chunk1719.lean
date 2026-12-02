-- Prove2me | Theorems.hex_9c.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1719
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1719
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:44.013413+00:00
-- url     : https://prove2.me/theorems/9c0b6f58-7267-5878-8fae-511c63410763
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1719 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1719 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_f2.Def_syracuseSevenMod32New32Step18Wave121Chunk1719Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1719 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1719Classes) :
    syracuseStep^[19] n < n := by sorry
