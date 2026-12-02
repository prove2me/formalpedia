-- Prove2me | Theorems.hex_60.hex_5c.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk18
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk18
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:50.374557+00:00
-- url     : https://prove2.me/theorems/605c179f-8211-5396-98c2-08400b01b984
-- title:
--   Syracuse 15-step descent, wave 20 chunk 18 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 18 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3b.hex_bc.Def_syracuseSevenMod32New30Step14Wave20Chunk18Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk18 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk18Classes) :
    syracuseStep^[15] n < n := by sorry
