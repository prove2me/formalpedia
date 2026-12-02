-- Prove2me | Theorems.hex_5f.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1185
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1185
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:13.175148+00:00
-- url     : https://prove2.me/theorems/5f26287e-2ee1-5c22-85cd-3290b9e0e572
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1185 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1185 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0c.hex_f4.Def_syracuseSevenMod32New32Step18Wave95Chunk1185Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1185 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1185Classes) :
    syracuseStep^[19] n < n := by sorry
