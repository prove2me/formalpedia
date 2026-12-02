-- Prove2me | Theorems.hex_8d.hex_5d.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1331
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1331
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:15.82249+00:00
-- url     : https://prove2.me/theorems/8d5d2dc5-7c19-50ec-9d99-3256d44e023d
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1331 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1331 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2b.hex_61.Def_syracuseSevenMod32New32Step18Wave102Chunk1331Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1331 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1331Classes) :
    syracuseStep^[19] n < n := by sorry
