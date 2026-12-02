-- Prove2me | Theorems.hex_b0.hex_a9.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1714
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1714
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:43.505988+00:00
-- url     : https://prove2.me/theorems/b0a96ee4-cb9d-5590-b75f-f1449ba21633
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1714 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1714 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ae.hex_b0.Def_syracuseSevenMod32New32Step18Wave121Chunk1714Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1714 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1714Classes) :
    syracuseStep^[19] n < n := by sorry
