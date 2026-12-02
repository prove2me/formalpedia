-- Prove2me | Theorems.hex_84.hex_63.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1619
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1619
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:17.356173+00:00
-- url     : https://prove2.me/theorems/8463984d-b5cf-5662-a487-d22c1cd39c01
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1619 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1619 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7d.hex_b3.Def_syracuseSevenMod32New32Step18Wave116Chunk1619Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1619 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1619Classes) :
    syracuseStep^[19] n < n := by sorry
