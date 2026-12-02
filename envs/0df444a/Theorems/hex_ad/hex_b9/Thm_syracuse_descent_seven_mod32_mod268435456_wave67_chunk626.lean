-- Prove2me | Theorems.hex_ad.hex_b9.Thm_syracuse_descent_seven_mod32_mod268435456_wave67_chunk626
-- name    : syracuse_descent_seven_mod32_mod268435456_wave67_chunk626
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:05:56.2001+00:00
-- url     : https://prove2.me/theorems/adb98fb6-fa58-5e82-8a62-48140f1e6add
-- title:
--   Syracuse 15-step descent, wave 67 chunk 626 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 67 chunk 626 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c8.hex_2f.Def_syracuseSevenMod32New32Step18Wave67Chunk626Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave67_chunk626 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave67Chunk626Classes) :
    syracuseStep^[19] n < n := by sorry
