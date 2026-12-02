-- Prove2me | Theorems.hex_77.hex_c0.Thm_syracuse_descent_seven_mod32_mod268435456_wave29_chunk191
-- name    : syracuse_descent_seven_mod32_mod268435456_wave29_chunk191
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:16:59.053417+00:00
-- url     : https://prove2.me/theorems/77c0e0b9-da71-5378-921e-b2ce3dced4d2
-- title:
--   Syracuse 15-step descent, wave 29 chunk 191 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 29 chunk 191 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8a.hex_a2.Def_syracuseSevenMod32New30Step14Wave29Chunk191Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave29_chunk191 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave29Chunk191Classes) :
    syracuseStep^[15] n < n := by sorry
