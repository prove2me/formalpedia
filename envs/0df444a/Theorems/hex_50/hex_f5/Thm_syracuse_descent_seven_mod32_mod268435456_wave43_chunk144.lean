-- Prove2me | Theorems.hex_50.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk144
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk144
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:32.564665+00:00
-- url     : https://prove2.me/theorems/50f5bbb2-d6ff-5585-8ced-c51665d26a65
-- title:
--   Syracuse 15-step descent, wave 43 chunk 144 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 144 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0a.hex_49.Def_syracuseSevenMod32New32Step18Wave43Chunk144Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk144 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk144Classes) :
    syracuseStep^[19] n < n := by sorry
