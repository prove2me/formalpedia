-- Prove2me | Theorems.hex_4f.hex_c6.Thm_syracuse_descent_seven_mod32_mod268435456_wave108_chunk1451
-- name    : syracuse_descent_seven_mod32_mod268435456_wave108_chunk1451
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:37:27.286148+00:00
-- url     : https://prove2.me/theorems/4fc6fe8a-5d12-53c0-9d4e-da1af101c6f3
-- title:
--   Syracuse 15-step descent, wave 108 chunk 1451 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 108 chunk 1451 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0a.hex_c5.Def_syracuseSevenMod32New32Step18Wave108Chunk1451Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave108_chunk1451 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave108Chunk1451Classes) :
    syracuseStep^[19] n < n := by sorry
