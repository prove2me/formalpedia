-- Prove2me | Theorems.hex_d2.hex_87.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk565
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk565
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:44.636482+00:00
-- url     : https://prove2.me/theorems/d287c39b-f886-5875-828c-e9ab5063c69a
-- title:
--   Syracuse 15-step descent, wave 64 chunk 565 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 565 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_57.hex_f9.Def_syracuseSevenMod32New32Step18Wave64Chunk565Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk565 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk565Classes) :
    syracuseStep^[19] n < n := by sorry
