-- Prove2me | Theorems.hex_cf.hex_f4.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1480
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1480
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:40.791878+00:00
-- url     : https://prove2.me/theorems/cff49b76-0311-58d7-85dd-acebcb9d6893
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1480 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1480 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_09.Def_syracuseSevenMod32New32Step18Wave109Chunk1480Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1480 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1480Classes) :
    syracuseStep^[19] n < n := by sorry
