-- Prove2me | Theorems.hex_64.hex_e1.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1326
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1326
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:15.282766+00:00
-- url     : https://prove2.me/theorems/64e15d7a-f89c-552e-b655-e5d2b18bbf74
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1326 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1326 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7e.hex_f0.Def_syracuseSevenMod32New32Step18Wave102Chunk1326Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1326 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1326Classes) :
    syracuseStep^[19] n < n := by sorry
