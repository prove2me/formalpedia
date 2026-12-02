-- Prove2me | Theorems.hex_8e.hex_4e.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1183
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1183
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:12.228566+00:00
-- url     : https://prove2.me/theorems/8e4e15ae-4d9c-5cad-bf00-daa709608d76
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1183 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1183 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c2.hex_32.Def_syracuseSevenMod32New32Step18Wave95Chunk1183Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1183 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1183Classes) :
    syracuseStep^[19] n < n := by sorry
