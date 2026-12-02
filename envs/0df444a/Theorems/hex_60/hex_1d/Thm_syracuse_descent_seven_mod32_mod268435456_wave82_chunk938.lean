-- Prove2me | Theorems.hex_60.hex_1d.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk938
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk938
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:25.742156+00:00
-- url     : https://prove2.me/theorems/601d8737-91cd-5c1e-9766-f10872d418ea
-- title:
--   Syracuse 15-step descent, wave 82 chunk 938 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 938 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_68.hex_ff.Def_syracuseSevenMod32New32Step18Wave82Chunk938Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk938 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk938Classes) :
    syracuseStep^[19] n < n := by sorry
