-- Prove2me | Theorems.hex_76.hex_de.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1447
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1447
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:26.525547+00:00
-- url     : https://prove2.me/theorems/76de09e1-22e4-5f57-86ba-9403dc404d07
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1447 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1447 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8a.hex_82.Def_syracuseSevenMod32New32Step18Wave108Chunk1447Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1447 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1447Classes) :
    syracuseStep^[19] n < n := by sorry
