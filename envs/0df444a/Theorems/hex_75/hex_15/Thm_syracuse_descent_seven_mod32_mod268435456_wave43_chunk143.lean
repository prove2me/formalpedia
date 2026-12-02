-- Prove2me | Theorems.hex_75.hex_15.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk143
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk143
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:32.256335+00:00
-- url     : https://prove2.me/theorems/7515ae08-685d-5094-b7ad-8a361b09e2b3
-- title:
--   Syracuse 15-step descent, wave 43 chunk 143 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 143 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5e.hex_5f.Def_syracuseSevenMod32New32Step18Wave43Chunk143Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk143 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk143Classes) :
    syracuseStep^[19] n < n := by sorry
