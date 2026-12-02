-- Prove2me | Theorems.hex_79.hex_79.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1685
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1685
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:33.675743+00:00
-- url     : https://prove2.me/theorems/79798161-a3aa-5b07-803d-488087abf22c
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1685 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1685 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a5.hex_b5.Def_syracuseSevenMod32New32Step18Wave120Chunk1685Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1685 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1685Classes) :
    syracuseStep^[19] n < n := by sorry
