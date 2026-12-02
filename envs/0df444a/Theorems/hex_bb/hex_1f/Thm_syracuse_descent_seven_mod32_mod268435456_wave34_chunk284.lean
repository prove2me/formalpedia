-- Prove2me | Theorems.hex_bb.hex_1f.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk284
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk284
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:02.181294+00:00
-- url     : https://prove2.me/theorems/bb1f16d7-8919-5484-9182-55844ef78e21
-- title:
--   Syracuse 15-step descent, wave 34 chunk 284 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 284 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0e.hex_94.Def_syracuseSevenMod32New30Step14Wave34Chunk284Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk284 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk284Classes) :
    syracuseStep^[15] n < n := by sorry
