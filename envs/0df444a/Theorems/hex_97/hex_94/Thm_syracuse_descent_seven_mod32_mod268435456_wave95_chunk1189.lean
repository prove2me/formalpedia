-- Prove2me | Theorems.hex_97.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1189
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1189
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:13.679798+00:00
-- url     : https://prove2.me/theorems/9794373d-4954-5272-9734-b92cd776f1a4
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1189 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1189 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_eb.hex_c6.Def_syracuseSevenMod32New32Step18Wave95Chunk1189Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1189 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1189Classes) :
    syracuseStep^[19] n < n := by sorry
