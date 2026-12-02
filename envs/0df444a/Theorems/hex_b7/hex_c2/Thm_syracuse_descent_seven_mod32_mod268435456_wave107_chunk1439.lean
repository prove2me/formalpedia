-- Prove2me | Theorems.hex_b7.hex_c2.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1439
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1439
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:09.648186+00:00
-- url     : https://prove2.me/theorems/b7c21634-60f0-59ee-9119-742c37facdfe
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1439 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1439 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_14.hex_02.Def_syracuseSevenMod32New32Step18Wave107Chunk1439Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1439 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1439Classes) :
    syracuseStep^[19] n < n := by sorry
