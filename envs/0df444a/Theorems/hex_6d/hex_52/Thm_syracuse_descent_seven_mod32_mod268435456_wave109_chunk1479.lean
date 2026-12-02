-- Prove2me | Theorems.hex_6d.hex_52.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1479
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1479
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:40.924151+00:00
-- url     : https://prove2.me/theorems/6d52d90f-f5e9-593b-a83e-ca97ff13d77f
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1479 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1479 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ee.hex_1a.Def_syracuseSevenMod32New32Step18Wave109Chunk1479Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1479 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1479Classes) :
    syracuseStep^[19] n < n := by sorry
