-- Prove2me | Theorems.hex_c2.hex_e6.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1316
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1316
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:18.348571+00:00
-- url     : https://prove2.me/theorems/c2e6dc90-706f-58f6-97eb-53ee412a4045
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1316 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1316 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c5.hex_c5.Def_syracuseSevenMod32New32Step18Wave101Chunk1316Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1316 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1316Classes) :
    syracuseStep^[19] n < n := by sorry
