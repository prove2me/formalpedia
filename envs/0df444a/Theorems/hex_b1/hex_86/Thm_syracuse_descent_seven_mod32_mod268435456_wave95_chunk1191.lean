-- Prove2me | Theorems.hex_b1.hex_86.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1191
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1191
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:14.424669+00:00
-- url     : https://prove2.me/theorems/b186559c-8c31-54bf-acbd-e71028b1e592
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1191 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1191 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4b.hex_6e.Def_syracuseSevenMod32New32Step18Wave95Chunk1191Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1191 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1191Classes) :
    syracuseStep^[19] n < n := by sorry
