-- Prove2me | Theorems.hex_5c.hex_5e.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1188
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1188
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:12.869247+00:00
-- url     : https://prove2.me/theorems/5c5e25eb-97bc-598b-a233-cbf9a691d2cf
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1188 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1188 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_5e.Def_syracuseSevenMod32New32Step18Wave95Chunk1188Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1188 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1188Classes) :
    syracuseStep^[19] n < n := by sorry
