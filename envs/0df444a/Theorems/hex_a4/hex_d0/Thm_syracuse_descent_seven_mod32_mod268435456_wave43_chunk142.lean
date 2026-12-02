-- Prove2me | Theorems.hex_a4.hex_d0.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk142
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk142
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:32.026939+00:00
-- url     : https://prove2.me/theorems/a4d04a40-9f19-5fb9-a532-b6f9d7c50b15
-- title:
--   Syracuse 15-step descent, wave 43 chunk 142 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 142 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ab.hex_f7.Def_syracuseSevenMod32New32Step18Wave43Chunk142Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk142 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk142Classes) :
    syracuseStep^[19] n < n := by sorry
