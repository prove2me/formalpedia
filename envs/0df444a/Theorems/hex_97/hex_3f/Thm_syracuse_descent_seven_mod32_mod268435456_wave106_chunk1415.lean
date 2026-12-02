-- Prove2me | Theorems.hex_97.hex_3f.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1415
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1415
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:56.632555+00:00
-- url     : https://prove2.me/theorems/973f973e-12ae-538a-b96d-c4d87ee4f4aa
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1415 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1415 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_bf.Def_syracuseSevenMod32New32Step18Wave106Chunk1415Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1415 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1415Classes) :
    syracuseStep^[19] n < n := by sorry
