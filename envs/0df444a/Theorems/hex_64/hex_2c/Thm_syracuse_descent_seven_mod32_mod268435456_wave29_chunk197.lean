-- Prove2me | Theorems.hex_64.hex_2c.Thm_syracuse_descent_seven_mod32_mod268435456_wave29_chunk197
-- name    : syracuse_descent_seven_mod32_mod268435456_wave29_chunk197
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:16:59.567402+00:00
-- url     : https://prove2.me/theorems/642c8039-a59d-5b95-873b-2966db2c3387
-- title:
--   Syracuse 15-step descent, wave 29 chunk 197 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 29 chunk 197 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b5.hex_17.Def_syracuseSevenMod32New30Step14Wave29Chunk197Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave29_chunk197 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave29Chunk197Classes) :
    syracuseStep^[15] n < n := by sorry
