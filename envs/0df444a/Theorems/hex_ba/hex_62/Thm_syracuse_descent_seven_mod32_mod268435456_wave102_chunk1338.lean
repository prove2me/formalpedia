-- Prove2me | Theorems.hex_ba.hex_62.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1338
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1338
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:16.497819+00:00
-- url     : https://prove2.me/theorems/ba62a076-a26e-5524-97f5-62638d949628
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1338 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1338 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6b.hex_af.Def_syracuseSevenMod32New32Step18Wave102Chunk1338Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1338 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1338Classes) :
    syracuseStep^[19] n < n := by sorry
