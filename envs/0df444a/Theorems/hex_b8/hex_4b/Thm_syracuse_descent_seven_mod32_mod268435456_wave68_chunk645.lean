-- Prove2me | Theorems.hex_b8.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk645
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk645
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:46.769011+00:00
-- url     : https://prove2.me/theorems/b84bb166-1737-527d-8335-6fb13035b8d3
-- title:
--   Syracuse 15-step descent, wave 68 chunk 645 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 645 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_64.Def_syracuseSevenMod32New32Step18Wave68Chunk645Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk645 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk645Classes) :
    syracuseStep^[19] n < n := by sorry
