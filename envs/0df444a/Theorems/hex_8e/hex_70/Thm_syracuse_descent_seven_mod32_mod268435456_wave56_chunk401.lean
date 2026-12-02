-- Prove2me | Theorems.hex_8e.hex_70.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk401
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk401
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:39.561862+00:00
-- url     : https://prove2.me/theorems/8e70b5ea-9724-5f56-b23a-483ea55ef9ef
-- title:
--   Syracuse 15-step descent, wave 56 chunk 401 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 401 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_02.hex_09.Def_syracuseSevenMod32New32Step18Wave56Chunk401Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk401 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk401Classes) :
    syracuseStep^[19] n < n := by sorry
