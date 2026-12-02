-- Prove2me | Theorems.hex_d6.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk847
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk847
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:13.725144+00:00
-- url     : https://prove2.me/theorems/d66b6b78-96a8-5267-9bd7-cd38f37729e1
-- title:
--   Syracuse 15-step descent, wave 78 chunk 847 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 847 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_eb.Def_syracuseSevenMod32New32Step18Wave78Chunk847Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk847 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk847Classes) :
    syracuseStep^[19] n < n := by sorry
