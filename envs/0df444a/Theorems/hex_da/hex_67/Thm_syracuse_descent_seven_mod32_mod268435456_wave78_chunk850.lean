-- Prove2me | Theorems.hex_da.hex_67.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk850
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk850
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:13.674326+00:00
-- url     : https://prove2.me/theorems/da67cc73-d6f7-58f3-8e55-2bc1cda6f467
-- title:
--   Syracuse 15-step descent, wave 78 chunk 850 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 850 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b4.hex_dd.Def_syracuseSevenMod32New32Step18Wave78Chunk850Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk850 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk850Classes) :
    syracuseStep^[19] n < n := by sorry
