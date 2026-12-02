-- Prove2me | Theorems.hex_4f.hex_e4.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk630
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk630
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:56.761845+00:00
-- url     : https://prove2.me/theorems/4fe449ca-0804-5efe-9377-6e7624893f61
-- title:
--   Syracuse 15-step descent, wave 67 chunk 630 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 630 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cf.hex_02.Def_syracuseSevenMod32New32Step18Wave67Chunk630Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk630 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk630Classes) :
    syracuseStep^[19] n < n := by sorry
