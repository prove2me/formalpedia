-- Prove2me | Theorems.hex_8e.hex_e1.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk772
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk772
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:11.157496+00:00
-- url     : https://prove2.me/theorems/8ee12740-ea04-5a45-b74e-85a56b2a43a0
-- title:
--   Syracuse 15-step descent, wave 74 chunk 772 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 772 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_46.hex_90.Def_syracuseSevenMod32New32Step18Wave74Chunk772Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk772 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk772Classes) :
    syracuseStep^[19] n < n := by sorry
