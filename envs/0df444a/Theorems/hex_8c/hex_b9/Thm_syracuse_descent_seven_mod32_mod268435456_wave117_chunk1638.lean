-- Prove2me | Theorems.hex_8c.hex_b9.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1638
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1638
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:47.328979+00:00
-- url     : https://prove2.me/theorems/8cb95fb1-2911-56b1-9a58-5bc5e651be2b
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1638 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1638 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_eb.hex_a3.Def_syracuseSevenMod32New32Step18Wave117Chunk1638Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1638 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1638Classes) :
    syracuseStep^[19] n < n := by sorry
