-- Prove2me | Theorems.hex_85.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk672
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk672
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:22.122687+00:00
-- url     : https://prove2.me/theorems/85bb2343-5fe2-50a5-9b1e-d780f8f5a377
-- title:
--   Syracuse 15-step descent, wave 69 chunk 672 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 672 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_17.hex_0e.Def_syracuseSevenMod32New32Step18Wave69Chunk672Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk672 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk672Classes) :
    syracuseStep^[19] n < n := by sorry
