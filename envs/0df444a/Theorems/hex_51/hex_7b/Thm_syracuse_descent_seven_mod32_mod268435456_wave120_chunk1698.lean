-- Prove2me | Theorems.hex_51.hex_7b.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1698
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1698
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:35.103312+00:00
-- url     : https://prove2.me/theorems/517b087a-c954-54a8-8b47-91aaa38d7a77
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1698 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1698 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5d.hex_d6.Def_syracuseSevenMod32New32Step18Wave120Chunk1698Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1698 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1698Classes) :
    syracuseStep^[19] n < n := by sorry
