-- Prove2me | Theorems.hex_90.hex_b6.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1058
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1058
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:12.260179+00:00
-- url     : https://prove2.me/theorems/90b61348-1114-5ba1-bf8d-31bfaca0cbc6
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1058 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1058 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a7.hex_22.Def_syracuseSevenMod32New32Step18Wave88Chunk1058Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1058 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1058Classes) :
    syracuseStep^[19] n < n := by sorry
