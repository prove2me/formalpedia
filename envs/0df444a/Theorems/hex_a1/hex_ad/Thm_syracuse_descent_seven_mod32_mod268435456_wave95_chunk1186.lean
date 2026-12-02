-- Prove2me | Theorems.hex_a1.hex_ad.Thm_syracuse_descent_seven_mod32_mod268435456_wave95_chunk1186
-- name    : syracuse_descent_seven_mod32_mod268435456_wave95_chunk1186
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:10:12.712385+00:00
-- url     : https://prove2.me/theorems/a1adad69-8882-501d-9a98-ed271c142009
-- title:
--   Syracuse 15-step descent, wave 95 chunk 1186 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 95 chunk 1186 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0c.hex_9e.Def_syracuseSevenMod32New32Step18Wave95Chunk1186Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave95_chunk1186 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave95Chunk1186Classes) :
    syracuseStep^[19] n < n := by sorry
