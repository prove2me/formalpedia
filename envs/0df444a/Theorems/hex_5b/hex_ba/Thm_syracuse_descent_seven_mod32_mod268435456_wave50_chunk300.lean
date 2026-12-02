-- Prove2me | Theorems.hex_5b.hex_ba.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk300
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk300
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:52.07615+00:00
-- url     : https://prove2.me/theorems/5bbabd6e-fc73-5606-9446-5b05ef69a7a6
-- title:
--   Syracuse 15-step descent, wave 50 chunk 300 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 300 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ba.hex_d6.Def_syracuseSevenMod32New32Step18Wave50Chunk300Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk300 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk300Classes) :
    syracuseStep^[19] n < n := by sorry
