-- Prove2me | Theorems.hex_5c.hex_61.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1465
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1465
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:38.899176+00:00
-- url     : https://prove2.me/theorems/5c61d732-d53d-59ac-82cb-4c34563cd05d
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1465 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1465 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_58.hex_ed.Def_syracuseSevenMod32New32Step18Wave109Chunk1465Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1465 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1465Classes) :
    syracuseStep^[19] n < n := by sorry
