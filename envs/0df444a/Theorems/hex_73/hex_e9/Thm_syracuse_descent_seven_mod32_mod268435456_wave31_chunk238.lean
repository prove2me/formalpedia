-- Prove2me | Theorems.hex_73.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk238
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk238
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:07.405012+00:00
-- url     : https://prove2.me/theorems/73e948cf-a642-5f2b-ac18-05ae7cbd8e01
-- title:
--   Syracuse 15-step descent, wave 31 chunk 238 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 238 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ed.hex_ad.Def_syracuseSevenMod32New30Step14Wave31Chunk238Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk238 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk238Classes) :
    syracuseStep^[15] n < n := by sorry
