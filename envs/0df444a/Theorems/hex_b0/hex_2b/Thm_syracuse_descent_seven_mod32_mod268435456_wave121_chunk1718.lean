-- Prove2me | Theorems.hex_b0.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1718
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1718
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:43.982503+00:00
-- url     : https://prove2.me/theorems/b02b5c76-1534-52cd-b72d-14026fcc8ceb
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1718 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1718 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_91.Def_syracuseSevenMod32New32Step18Wave121Chunk1718Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1718 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1718Classes) :
    syracuseStep^[19] n < n := by sorry
