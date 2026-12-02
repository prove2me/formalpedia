-- Prove2me | Theorems.hex_6d.hex_3d.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk536
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk536
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:42.838729+00:00
-- url     : https://prove2.me/theorems/6d3de756-a9dd-5c23-82f8-0ebc0023a4c4
-- title:
--   Syracuse 15-step descent, wave 62 chunk 536 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 536 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ea.hex_f3.Def_syracuseSevenMod32New32Step18Wave62Chunk536Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk536 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk536Classes) :
    syracuseStep^[19] n < n := by sorry
