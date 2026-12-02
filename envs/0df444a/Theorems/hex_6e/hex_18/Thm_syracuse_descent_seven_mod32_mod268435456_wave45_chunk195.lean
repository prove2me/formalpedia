-- Prove2me | Theorems.hex_6e.hex_18.Thm_syracuse_descent_seven_mod32_mod268435456_wave45_chunk195
-- name    : syracuse_descent_seven_mod32_mod268435456_wave45_chunk195
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:11:33.954588+00:00
-- url     : https://prove2.me/theorems/6e186d9e-e121-5c8d-b579-f8f65b316093
-- title:
--   Syracuse 15-step descent, wave 45 chunk 195 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 45 chunk 195 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_e1.Def_syracuseSevenMod32New32Step18Wave45Chunk195Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave45_chunk195 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave45Chunk195Classes) :
    syracuseStep^[19] n < n := by sorry
