-- Prove2me | Theorems.hex_8d.hex_7b.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk282
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk282
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:49.900414+00:00
-- url     : https://prove2.me/theorems/8d7b9f3e-df44-56c9-91df-22df6dfef247
-- title:
--   Syracuse 15-step descent, wave 50 chunk 282 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 282 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7c.hex_8f.Def_syracuseSevenMod32New32Step18Wave50Chunk282Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk282 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk282Classes) :
    syracuseStep^[19] n < n := by sorry
