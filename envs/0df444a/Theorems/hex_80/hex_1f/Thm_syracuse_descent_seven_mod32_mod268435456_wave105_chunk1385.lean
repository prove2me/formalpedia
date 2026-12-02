-- Prove2me | Theorems.hex_80.hex_1f.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1385
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1385
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:14.290338+00:00
-- url     : https://prove2.me/theorems/801fdfb6-8941-5b85-96ba-d07852e4e1ab
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1385 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1385 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a3.hex_75.Def_syracuseSevenMod32New32Step18Wave105Chunk1385Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1385 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1385Classes) :
    syracuseStep^[19] n < n := by sorry
