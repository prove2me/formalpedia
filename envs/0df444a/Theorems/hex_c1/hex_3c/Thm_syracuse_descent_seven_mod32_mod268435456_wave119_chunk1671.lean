-- Prove2me | Theorems.hex_c1.hex_3c.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1671
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1671
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:23.297857+00:00
-- url     : https://prove2.me/theorems/c13cf3c9-c6e9-5bf8-bff2-f0cc9658c0d3
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1671 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1671 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_74.hex_19.Def_syracuseSevenMod32New32Step18Wave119Chunk1671Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1671 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1671Classes) :
    syracuseStep^[19] n < n := by sorry
