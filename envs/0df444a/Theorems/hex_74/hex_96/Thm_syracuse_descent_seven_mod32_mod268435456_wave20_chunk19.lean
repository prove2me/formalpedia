-- Prove2me | Theorems.hex_74.hex_96.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk19
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk19
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:51.415002+00:00
-- url     : https://prove2.me/theorems/74962559-623c-5190-8724-d46d72978536
-- title:
--   Syracuse 15-step descent, wave 20 chunk 19 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 19 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_39.hex_15.Def_syracuseSevenMod32New30Step14Wave20Chunk19Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk19 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk19Classes) :
    syracuseStep^[15] n < n := by sorry
